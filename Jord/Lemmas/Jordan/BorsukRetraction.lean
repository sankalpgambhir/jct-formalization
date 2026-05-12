import Jord.Defs.GoBoard
import Jord.Defs.JordanProperty
import Jord.Defs.TopologicalPlane
import Jord.Brouwer.brouwer
import Jord.Brouwer.NoRetraction
import Jord.Lemmas.Jordan.SphereArc
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.LocPathConnected
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Piecewise
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Borsuk-style Retraction Argument for Jordan Curve Theorem

This file provides helper lemmas for proving that every point of a simple closed
curve C is in the closure of each connected component of Cᶜ (Mizar: Lm15,
jordan.miz lines 3823–3918).

## Proof outline (following Mizar jordan.miz + borsuk_4.miz)

The argument proceeds by contradiction:
1. Assume `c ∈ C \ closure P` for some component P of Cᶜ.
2. Then `frontier P ⊊ C` (since frontier P ⊆ C but c ∉ frontier P).
3. **Arc containment** (BORSUK_4:59): A proper closed subset of a simple closed
   curve is contained in an arc (a set homeomorphic to `[0,1]`).
4. **Retraction to arc** (Lm12): Via Tietze extension, any closed ball containing
   the arc admits a continuous retraction onto the arc.
5. **Pasting** (Lm13/Lm14): Combine the retraction with the identity on Pᶜ to get
   a continuous map from the closed ball to the closed ball minus a point.
6. **No retraction / Brouwer FPT**: Composing with radial projection and rotation
   gives a fixed-point-free continuous self-map of the closed ball, contradicting
   Brouwer's fixed point theorem.

## Main results

* `component_open_in_plane` : Components of Cᶜ are open in E2
* `frontier_component_subset_curve` : frontier P ⊆ C for component P of Cᶜ
* `scc_frontier_eq_curve` : If frontier P ⊊ C leads to contradiction via Borsuk
* `scc_component_closure_of_jordan` : c ∈ C → c ∈ closure P

## References

* Kornilowicz, A. "Jordan Curve Theorem" (jordan.miz), Mizar Mathematical Library
* Shidama, Y. et al. "Borsuk's theorem on homotopy types" (borsuk_4.miz), MML
-/

open Set Topology Filter Metric

noncomputable section

-- ============================================================================
-- Section 1: Component topology lemmas
-- ============================================================================

/-- A connected component P of Cᶜ is open when C is closed.
    This uses local connectedness of E2: components of open sets in locally
    connected spaces are open. -/
lemma component_open_in_plane (C : Set E2) (hCclosed : IsClosed C)
    (P : Set E2) (hPpre : IsPreconnected P) (hPne : P.Nonempty)
    (hPsub : P ⊆ Cᶜ)
    (hPmax : ∀ Q, IsPreconnected Q → P ⊆ Q → Q ⊆ Cᶜ → Q = P) :
    IsOpen P := by
  obtain ⟨x, hx⟩ := hPne
  have hPsub' : P ⊆ connectedComponentIn Cᶜ x :=
    hPpre.subset_connectedComponentIn hx hPsub
  have hccEq : connectedComponentIn Cᶜ x = P :=
    hPmax _ isPreconnected_connectedComponentIn hPsub'
      (connectedComponentIn_subset _ _)
  exact hccEq ▸ hCclosed.isOpen_compl.connectedComponentIn

/-- frontier P ⊆ C for any open set P ⊆ Cᶜ when C is closed.
    Since P is open, interior P = P, so frontier P = closure P \ P.
    Any x ∈ frontier P is in closure P (⊆ closure Cᶜ) but not in P.
    If x ∈ Cᶜ, then x is in the same connected component as some point of P
    (since x ∈ closure P), so x ∈ P by maximality — contradiction.
    Hence x ∈ C. -/
lemma frontier_component_subset_curve (C : Set E2) (hCclosed : IsClosed C)
    (P : Set E2) (hPopen : IsOpen P) (hPpre : IsPreconnected P)
    (hPne : P.Nonempty) (hPsub : P ⊆ Cᶜ)
    (hPmax : ∀ Q, IsPreconnected Q → P ⊆ Q → Q ⊆ Cᶜ → Q = P) :
    frontier P ⊆ C := by
  intro x hx
  rw [← closure_diff_interior, hPopen.interior_eq] at hx
  obtain ⟨hxcl, hxnP⟩ := hx
  by_contra hxC
  -- x ∈ Cᶜ, x ∈ closure P, x ∉ P
  have hxCc : x ∈ Cᶜ := hxC
  set Q := connectedComponentIn Cᶜ x
  have hQpre : IsPreconnected Q := isPreconnected_connectedComponentIn
  have hQsub : Q ⊆ Cᶜ := connectedComponentIn_subset _ _
  have hQopen : IsOpen Q := hCclosed.isOpen_compl.connectedComponentIn
  have hxQ : x ∈ Q := mem_connectedComponentIn hxCc
  -- Q ∩ P ≠ ∅ because x ∈ closure P and Q is an open neighborhood of x
  have hQPne : (Q ∩ P).Nonempty :=
    mem_closure_iff_nhds.mp hxcl Q (hQopen.mem_nhds hxQ)
  -- P ∪ Q is preconnected and ⊆ Cᶜ, so P ∪ Q = P by maximality
  have hPQne : (P ∩ Q).Nonempty := by rwa [inter_comm] at hQPne
  have hPQpre : IsPreconnected (P ∪ Q) := hPpre.union' hPQne hQpre
  have hPQ : P ∪ Q = P :=
    hPmax (P ∪ Q) hPQpre subset_union_left (union_subset hPsub hQsub)
  exact hxnP (hPQ ▸ subset_union_right (s := P) hxQ)

-- ============================================================================
-- Section 2: Arc containment (BORSUK_4:59)
-- ============================================================================

/-- A proper closed subset of a simple closed curve is contained in a set
    homeomorphic to the unit interval [0,1] (an "arc").

    Mizar: BORSUK_4:59 (borsuk_4.miz).
    Proof sketch: The SCC C ≅ S¹. A proper closed subset F ⊊ S¹ misses some
    point c. Via stereographic projection S¹ \ {c} ≅ ℝ, F maps to a compact
    K ⊆ ℝ, hence K ⊆ [a,b]. The preimage of [a,b] is a closed arc A ⊇ F
    with A ≅ [0,1].

    The arc A ⊆ C and A is closed (as a compact subset of the Hausdorff space E2). -/
lemma proper_closed_subset_scc_in_arc (C : Set E2) (hC : IsSimpleClosedCurve C)
    (F : Set E2) (hF : F ⊆ C) (hFclosed : IsClosed F) (hFproper : F ≠ C) :
    ∃ A : Set E2, F ⊆ A ∧ A ⊆ C ∧ IsClosed A ∧
      ∃ (a b : E2), ∃ h : Set.Icc (0 : ℝ) 1 ≃ₜ A, True := by
  obtain ⟨f, hfinj, hfcont, hfrange⟩ := hC
  have hS_compact : CompactSpace (Metric.sphere (0 : ℝ × ℝ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let K : Set (ℝ × ℝ) := Subtype.val '' (f ⁻¹' F)
  have hKsub : K ⊆ Metric.sphere (0 : ℝ × ℝ) 1 := by
    intro x hx
    rcases hx with ⟨u, _, rfl⟩
    exact u.2
  have hKclosed : IsClosed K := by
    have hpreClosed : IsClosed (f ⁻¹' F) := hFclosed.preimage hfcont
    exact (hpreClosed.isCompact.image continuous_subtype_val).isClosed
  obtain ⟨y, hyC, hyF⟩ : ∃ y, y ∈ C ∧ y ∉ F := by
    exact Set.exists_of_ssubset (lt_of_le_of_ne hF hFproper)
  rcases hfrange ▸ hyC with ⟨u, rfl⟩
  have hu_not_K : (u : ℝ × ℝ) ∉ K := by
    intro huK
    rcases huK with ⟨v, hvF, hvu⟩
    have hv_eq : v = u := by
      apply Subtype.ext
      simpa using hvu
    exact hyF (hv_eq ▸ hvF)
  have hKproper : K ≠ Metric.sphere (0 : ℝ × ℝ) 1 := by
    intro hEq
    have huK : (u : ℝ × ℝ) ∈ K := by simpa [hEq] using u.2
    exact hu_not_K huK
  obtain ⟨A₀, hKA₀, hA₀S, hA₀closed, h₀, _⟩ :=
    proper_closed_subset_sphere_in_arc K hKsub hKclosed hKproper
  let gS : Set.Icc (0 : ℝ) 1 → Metric.sphere (0 : ℝ × ℝ) 1 := fun t =>
    ⟨(h₀ t : ℝ × ℝ), hA₀S (h₀ t).2⟩
  let g : Set.Icc (0 : ℝ) 1 → E2 := fun t => f (gS t)
  let A : Set E2 := Set.range g
  have hgScont : Continuous gS :=
    (continuous_subtype_val.comp h₀.continuous).subtype_mk _
  have hgcont : Continuous g := hfcont.comp hgScont
  have hginj : Function.Injective g := by
    intro t₁ t₂ hEq
    have hval : ((h₀ t₁ : A₀) : ℝ × ℝ) = (h₀ t₂ : ℝ × ℝ) := by
      simpa [g, gS] using congrArg Subtype.val (hfinj hEq)
    exact h₀.injective (Subtype.ext hval)
  have hFA : F ⊆ A := by
    intro x hxF
    rcases hfrange ▸ (hF hxF) with ⟨u, rfl⟩
    have huK : (u : ℝ × ℝ) ∈ K := ⟨u, hxF, rfl⟩
    have huA₀ : (u : ℝ × ℝ) ∈ A₀ := hKA₀ huK
    obtain ⟨t, ht⟩ := h₀.surjective ⟨(u : ℝ × ℝ), huA₀⟩
    refine ⟨t, ?_⟩
    dsimp [g, gS]
    have htu : (h₀ t : ℝ × ℝ) = (u : ℝ × ℝ) := congrArg Subtype.val ht
    simpa [htu]
  have hAC : A ⊆ C := by
    intro x hx
    rcases hx with ⟨t, rfl⟩
    exact hfrange ▸ ⟨gS t, rfl⟩
  have hAclosed : IsClosed A := by
    unfold A
    exact (isCompact_range hgcont).isClosed
  let hA : Set.Icc (0 : ℝ) 1 ≃ₜ A := (hgcont.isClosedEmbedding hginj).isEmbedding.toHomeomorph
  refine ⟨A, hFA, hAC, hAclosed, 0, 0, hA, trivial⟩

-- ============================================================================
-- Section 3: Retraction to arc via Tietze (Lm12)
-- ============================================================================

/-- A closed ball admits a continuous retraction onto any arc (homeomorphic
    copy of [0,1]) contained in it.

    Mizar: Lm12 (jordan.miz lines 3421–3467).
    Proof: The arc A ≅ [0,1] via homeomorphism h. The inverse h⁻¹: A → [0,1]
    is continuous on the closed set A ⊆ closedBall. By Tietze extension,
    h⁻¹ extends to f: closedBall → ℝ. Clamping f to [0,1] and composing
    with h gives R: closedBall → A with R|_A = id. -/
lemma arc_retraction_in_disk (p : E2) (r : ℝ) (hr : 0 < r)
    (A : Set E2) (hAclosed : IsClosed A) (hAsub : A ⊆ closedBall p r)
    (hAne : A.Nonempty)
    (hAarc : ∃ h : Set.Icc (0 : ℝ) 1 ≃ₜ A, True) :
    ∃ R : closedBall p r → A, Continuous R ∧
      ∀ x : closedBall p r, (x : E2) ∈ A → (R x : E2) = x := by
  obtain ⟨h, _⟩ := hAarc
  -- Build ContinuousMap f : A → ℝ via val ∘ h.symm
  let f : C(↥A, ℝ) := ⟨fun a => ((h.symm a : Icc (0 : ℝ) 1) : ℝ),
    continuous_subtype_val.comp h.symm.continuous⟩
  -- Tietze: extend f to g : C(E2, ℝ) with g|_A = f
  obtain ⟨g, hg_ext⟩ := ContinuousMap.exists_restrict_eq hAclosed f
  -- R : closedBall → A via clamp ∘ g ∘ inclusion, then h
  let R : closedBall p r → ↥A := fun x =>
    h (Set.projIcc (0 : ℝ) 1 zero_le_one (g (x : E2)))
  refine ⟨R, ?_, ?_⟩
  · -- Continuity
    exact h.continuous.comp (continuous_projIcc.comp (g.continuous.comp continuous_subtype_val))
  · -- Retraction: R(x) = x when x ∈ A
    intro x hxA
    simp only [R]
    -- Extract: g at x equals f at ⟨x, hxA⟩
    have hg_eq : g (x : E2) = ((h.symm ⟨(x : E2), hxA⟩ : Icc (0 : ℝ) 1) : ℝ) := by
      have := DFunLike.ext_iff.mp hg_ext ⟨(x : E2), hxA⟩
      simp [ContinuousMap.restrict, f] at this
      exact this
    rw [hg_eq, Set.projIcc_of_mem zero_le_one (h.symm ⟨(x : E2), hxA⟩).prop]
    exact congr_arg Subtype.val (h.apply_symm_apply ⟨(x : E2), hxA⟩)

-- ============================================================================
-- Section 4: Pasting construction (Lm13)
-- ============================================================================

/-- Pasting construction for the bounded component case (Lm13).

    Given a bounded component P of Cᶜ enclosed in ball(p,r) with p ∈ P,
    and a retraction R from closedBall(p,r) to an arc A ⊇ frontier P,
    we paste R and id to get g : closedBall(p,r) → closedBall(p,r) that
    avoids p and fixes sphere points.

    On closure P: g = R (retraction to A ⊆ C).
      - g(x) ∈ A ⊆ C ⊆ ball(p,r) ⊆ closedBall, and g(x) ≠ p since p ∈ Cᶜ.
    On Pᶜ: g = id (identity).
      - g(x) = x ∈ closedBall, and g(x) ≠ p since p ∈ P, so p ∉ Pᶜ.
    Agreement on frontier: for x ∈ frontier P = closure P ∩ Pᶜ,
      R(x) = x since frontier P ⊆ A and R is a retraction.

    Mizar: Lm13 (jordan.miz lines 3475–3660). -/
private lemma sphere_disjoint_closure_of_sub_ball {p : E2} {r : ℝ}
    {P : Set E2} {A C : Set E2}
    (hPopen : IsOpen P) (hPball : P ⊆ ball p r)
    (hfront : frontier P ⊆ A) (hAsub : A ⊆ C) (hCsub : C ⊆ ball p r) :
    Disjoint (closure P) (sphere p r) := by
  rw [Set.disjoint_left]
  intro x hxcl hxs
  have hxnP : x ∉ P := by
    intro h; linarith [mem_ball.mp (hPball h), mem_sphere.mp hxs]
  have hxfP : x ∈ frontier P :=
    ⟨hxcl, by rw [hPopen.interior_eq]; exact hxnP⟩
  linarith [mem_ball.mp (hCsub (hAsub (hfront hxfP))), mem_sphere.mp hxs]

lemma pasting_to_punctured_disk
    (p : E2) (r : ℝ) (hr : 0 < r)
    (C : Set E2) (hCclosed : IsClosed C) (hCsub : C ⊆ ball p r)
    (P : Set E2) (hPopen : IsOpen P) (hPpre : IsPreconnected P)
    (hPne : P.Nonempty) (hPsub : P ⊆ Cᶜ) (hp : p ∈ P)
    (hPmax : ∀ Q, IsPreconnected Q → P ⊆ Q → Q ⊆ Cᶜ → Q = P)
    (hPball : P ⊆ ball p r)
    (A : Set E2) (hAsub : A ⊆ C) (hAclosed : IsClosed A)
    (hfront : frontier P ⊆ A)
    (R : closedBall p r → A) (hRcont : Continuous R)
    (hRretract : ∀ x : closedBall p r, (x : E2) ∈ A → (R x : E2) = x) :
    ∃ g : closedBall p r → closedBall p r,
      Continuous g ∧ (∀ x, (g x : E2) ≠ p) ∧
      (∀ x : closedBall p r, (x : E2) ∈ sphere p r → (g x : E2) = x) := by
  classical
  have hAcball : A ⊆ closedBall p r := (hAsub.trans hCsub).trans ball_subset_closedBall
  have h_disj := sphere_disjoint_closure_of_sub_ball hPopen hPball hfront hAsub hCsub
  -- The splitting set: closure P pulled back to the closedBall subtype
  let S : Set (closedBall p r) := Subtype.val ⁻¹' closure P
  have hS_closed : IsClosed S := isClosed_closure.preimage continuous_subtype_val
  haveI : ∀ a, Decidable (a ∈ S) := fun a => Classical.dec _
  -- Two branches
  let f₁ : closedBall p r → closedBall p r := fun x =>
    ⟨(R x : E2), hAcball (R x).prop⟩
  let f₂ : closedBall p r → closedBall p r := id
  -- Piecewise definition
  let g : closedBall p r → closedBall p r := S.piecewise f₁ f₂
  refine ⟨g, ?_, ?_, ?_⟩
  · -- Continuity via continuous_piecewise
    apply continuous_piecewise
    · -- Agreement on frontier of S
      intro a ha
      have haclP : (a : E2) ∈ closure P := by
        have h := frontier_subset_closure ha; rwa [hS_closed.closure_eq] at h
      have hanP : (a : E2) ∉ P := by
        intro haP
        exact ha.2 (interior_maximal (preimage_mono (subset_closure (s := P)))
          (hPopen.preimage continuous_subtype_val) haP)
      exact Subtype.ext (hRretract a (hfront ⟨haclP, by rw [hPopen.interior_eq]; exact hanP⟩))
    · -- ContinuousOn f₁ on closure S = S (S is closed)
      rw [hS_closed.closure_eq]
      exact ((continuous_subtype_val.comp hRcont).subtype_mk _).continuousOn
    · -- ContinuousOn f₂ (identity)
      exact continuousOn_id
  · -- g avoids p
    intro x
    show (g x : E2) ≠ p
    by_cases hx : x ∈ S
    · -- x ∈ S: g(x) = f₁(x), R(x) ∈ A ⊆ C, but p ∈ P ⊆ Cᶜ
      simp only [g, Set.piecewise, hx, if_pos]
      intro heq
      exact hPsub hp (hAsub (show p ∈ A from heq ▸ (R x).prop))
    · -- x ∉ S: g(x) = x, but p ∈ closure P so p ∈ S
      simp only [g, Set.piecewise, hx, if_neg, not_false_eq_true, f₂, id]
      intro heq
      have : p ∈ closure P := subset_closure hp
      rw [← heq] at this
      exact hx this
  · -- g fixes sphere
    intro x hxs
    show (g x : E2) = (x : E2)
    have hxnS : x ∉ S := fun hxcl =>
      Set.disjoint_left.mp h_disj hxcl hxs
    simp [g, Set.piecewise, hxnS, f₂]

-- ============================================================================
-- Section 4b: Pasting construction for unbounded case (Lm14)
-- ============================================================================

/-- Pasting construction for the unbounded component case (Lm14).

    When P is unbounded, we use a center q ∈ Cᶜ \ P (from the other Jordan
    component) and a radius r such that C ⊆ ball(q,r) and sphere(q,r) ⊆ P.

    On Pᶜ: g = R (retraction to A ⊆ C).
      - g(x) ∈ A ⊆ C, and g(x) ≠ q since q ∈ Cᶜ.
    On P: g = id (identity).
      - g(x) = x, and g(x) ≠ q since q ∉ P.
    Agreement on frontier: for x ∈ frontier(Pᶜ) = frontier P,
      x ∈ frontier P ⊆ A and R is a retraction, so R(x) = x.

    Mizar: Lm14 (jordan.miz lines 3996–4132). -/
lemma pasting_to_punctured_disk_unbounded
    (q : E2) (r : ℝ) (hr : 0 < r)
    (C : Set E2) (hCclosed : IsClosed C) (hCsub : C ⊆ ball q r)
    (P : Set E2) (hPopen : IsOpen P) (hPpre : IsPreconnected P)
    (hPne : P.Nonempty) (hPsub : P ⊆ Cᶜ)
    (hq_compl : q ∈ Cᶜ) (hq_not_P : q ∉ P)
    (hPmax : ∀ Q, IsPreconnected Q → P ⊆ Q → Q ⊆ Cᶜ → Q = P)
    (hsphere_P : sphere q r ⊆ P)
    (A : Set E2) (hAsub : A ⊆ C) (hAclosed : IsClosed A)
    (hfront : frontier P ⊆ A)
    (R : closedBall q r → A) (hRcont : Continuous R)
    (hRretract : ∀ x : closedBall q r, (x : E2) ∈ A → (R x : E2) = x) :
    ∃ g : closedBall q r → closedBall q r,
      Continuous g ∧ (∀ x, (g x : E2) ≠ q) ∧
      (∀ x : closedBall q r, (x : E2) ∈ sphere q r → (g x : E2) = x) := by
  classical
  have hAcball : A ⊆ closedBall q r := (hAsub.trans hCsub).trans ball_subset_closedBall
  -- The splitting set: complement of P pulled back to closedBall subtype
  let S : Set (closedBall q r) := Subtype.val ⁻¹' Pᶜ
  have hS_closed : IsClosed S := hPopen.isClosed_compl.preimage continuous_subtype_val
  haveI : ∀ a, Decidable (a ∈ S) := fun a => Classical.dec _
  -- Two branches: retraction on S (= Pᶜ), identity on Sᶜ (= P)
  let f₁ : closedBall q r → closedBall q r := fun x =>
    ⟨(R x : E2), hAcball (R x).prop⟩
  let f₂ : closedBall q r → closedBall q r := id
  let g : closedBall q r → closedBall q r := S.piecewise f₁ f₂
  refine ⟨g, ?_, ?_, ?_⟩
  · -- Continuity via continuous_piecewise
    apply continuous_piecewise
    · -- Agreement on frontier of S
      intro a ha
      -- a ∈ frontier S: val(a) ∈ Pᶜ (from S closed)
      have haclPc : (a : E2) ∈ Pᶜ := by
        have h := frontier_subset_closure ha; rwa [hS_closed.closure_eq] at h
      -- val(a) ∈ closure P (a is limit of Sᶜ = ⁻¹' P elements)
      have haclP : (a : E2) ∈ closure P := by
        have hSc_eq : Sᶜ = Subtype.val ⁻¹' P := by ext x; simp [S]
        have hSc_sub : Sᶜ ⊆ Subtype.val ⁻¹' closure P := by
          rw [hSc_eq]; exact preimage_mono subset_closure
        have ha_clSc : a ∈ closure Sᶜ := by rw [closure_compl]; exact ha.2
        exact closure_minimal hSc_sub (isClosed_closure.preimage continuous_subtype_val) ha_clSc
      -- val(a) ∈ Pᶜ ∩ closure P = frontier P ⊆ A
      have hafP : (a : E2) ∈ frontier P := by
        exact ⟨haclP, by rw [hPopen.interior_eq]; exact haclPc⟩
      exact Subtype.ext (hRretract a (hfront hafP))
    · -- ContinuousOn f₁ on closure S = S (S is closed)
      rw [hS_closed.closure_eq]
      exact ((continuous_subtype_val.comp hRcont).subtype_mk _).continuousOn
    · -- ContinuousOn f₂ (identity)
      exact continuousOn_id
  · -- g avoids q
    intro x
    show (g x : E2) ≠ q
    by_cases hx : x ∈ S
    · -- x ∈ S (= Pᶜ): g(x) = R(x) ∈ A ⊆ C, but q ∈ Cᶜ
      simp only [g, Set.piecewise, hx, if_pos]
      intro heq
      exact hq_compl (hAsub (show q ∈ A from heq ▸ (R x).prop))
    · -- x ∉ S = Pᶜ, so val(x) ∈ P: g(x) = x, but q ∉ P
      simp only [g, Set.piecewise, hx, if_neg, not_false_eq_true, f₂, id]
      intro heq
      have : (x : E2) ∈ P := by
        simp only [S, mem_preimage, mem_compl_iff, not_not] at hx; exact hx
      exact hq_not_P (heq ▸ this)
  · -- g fixes sphere
    intro x hxs
    show (g x : E2) = (x : E2)
    have hxnS : x ∉ S := by
      simp only [S, mem_preimage, mem_compl_iff, not_not]
      exact hsphere_P hxs
    simp [g, Set.piecewise, hxnS, f₂]

-- ============================================================================
-- Section 5: No-retraction for general closed ball
-- ============================================================================

/-- There is no continuous retraction from closedBall(p,r) to sphere(p,r)
    when the ambient space has dimension ≥ 1 and r > 0.
    Proved by composing with the antipodal map to get a fixed-point-free
    continuous self-map of the closed ball, contradicting Brouwer FPT.

    If g maps closedBall to sphere fixing sphere, define h(x) = 2p - g(x).
    h maps closedBall to closedBall (since ‖h(x) - p‖ = ‖p - g(x)‖ = r).
    Brouwer gives a fixed point x₀: 2p - g(x₀) = x₀.
    Then ‖g(x₀) - p‖ = ‖p - x₀‖ = r, so x₀ ∈ sphere, so g(x₀) = x₀.
    Then 2p - x₀ = x₀, i.e. p = x₀, but ‖x₀ - p‖ = r > 0, contradiction. -/
theorem no_retraction_closedBall_sphere_general
    (p : E2) (r : ℝ) (hr : 0 < r)
    (g : closedBall p r → E2) (hg_cont : Continuous g)
    (hg_sphere : ∀ x, g x ∈ sphere p r)
    (hg_fix : ∀ x : closedBall p r, (x : E2) ∈ sphere p r → g x = x) :
    False := by
  have hg_norm : ∀ x : closedBall p r, ‖g x - p‖ = r := by
    intro x; rw [← dist_eq_norm]; exact mem_sphere.mp (hg_sphere x)
  let h : closedBall p r → closedBall p r := fun x =>
    ⟨2 • p - g x, by
      rw [mem_closedBall, dist_eq_norm]
      have : ‖2 • p - g x - p‖ = ‖p - g x‖ := by congr 1; abel
      rw [this, norm_sub_rev]
      exact le_of_eq (hg_norm x)⟩
  have hh_cont : Continuous h := by
    apply Continuous.subtype_mk
    exact continuous_const.sub hg_cont
  obtain ⟨⟨x₀, hx₀mem⟩, hfp⟩ := brouwer_fixed_point (closedBall p r)
    (convex_closedBall p r) (isCompact_closedBall p r)
    ⟨p, mem_closedBall_self hr.le⟩ ⟨h, hh_cont⟩
  have hval : 2 • p - g ⟨x₀, hx₀mem⟩ = x₀ := congr_arg Subtype.val hfp
  have hg_eq : g ⟨x₀, hx₀mem⟩ = 2 • p - x₀ := by
    have := hval; rw [sub_eq_iff_eq_add] at this; rw [add_comm] at this
    exact (eq_sub_of_add_eq this.symm)
  have hx₀_sphere : x₀ ∈ sphere p r := by
    rw [mem_sphere, dist_eq_norm]
    have h1 := hg_norm ⟨x₀, hx₀mem⟩
    rw [hg_eq] at h1
    have : ‖2 • p - x₀ - p‖ = ‖p - x₀‖ := by congr 1; abel
    rw [this, norm_sub_rev] at h1; exact h1
  have hg_id := hg_fix ⟨x₀, hx₀mem⟩ hx₀_sphere
  have hp_eq : p = x₀ := by
    -- From hval: 2 • p - g(x₀) = x₀, and hg_id: g(x₀) = x₀
    rw [hg_id] at hval; simp only [Subtype.coe_mk] at hval
    -- hval : (2 : ℕ) • p - x₀ = x₀
    have h1 : (2 : ℕ) • p = (2 : ℕ) • x₀ := by
      rw [sub_eq_iff_eq_add] at hval; rw [two_nsmul x₀]; exact hval
    have h2 : (2 : ℕ) • (p - x₀) = 0 := by rw [nsmul_sub, h1, sub_self]
    have h3 : (2 : ℝ) • (p - x₀) = 0 := by rw [two_smul, ← two_nsmul]; exact h2
    exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_left (by norm_num))
  have : ‖x₀ - p‖ = r := by rwa [mem_sphere, dist_eq_norm] at hx₀_sphere
  rw [← hp_eq, sub_self, norm_zero] at this; linarith

-- ============================================================================
-- Section 6: Disk projection (DiskProj)
-- ============================================================================

/-- Radial projection from the center maps closedBall \ {center} → sphere.
    DiskProj(p,r)(x) = p + r • (x - p) / ‖x - p‖
    Mizar: DiskProj(p,r,p) (jordan.miz Th64–65) -/
def DiskProj (p : E2) (r : ℝ) (x : E2) (_ : x ≠ p) : E2 :=
  p + (r / ‖x - p‖) • (x - p)

lemma DiskProj_mem_sphere (p : E2) (r : ℝ) (hr : 0 < r)
    (x : E2) (hx : x ≠ p) : DiskProj p r x hx ∈ sphere p r := by
  simp only [DiskProj, mem_sphere, dist_eq_norm]
  have hne : ‖x - p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have hnn : (0 : ℝ) ≤ r / ‖x - p‖ := div_nonneg hr.le (norm_nonneg _)
  calc ‖p + (r / ‖x - p‖) • (x - p) - p‖
      = ‖(r / ‖x - p‖) • (x - p)‖ := by congr 1; abel
    _ = r / ‖x - p‖ * ‖x - p‖ := by rw [norm_smul, Real.norm_of_nonneg hnn]
    _ = r := div_mul_cancel₀ _ hne

lemma DiskProj_fix_sphere (p : E2) (r : ℝ) (hr : 0 < r)
    (x : E2) (hx : x ≠ p) (hxs : x ∈ sphere p r) :
    DiskProj p r x hx = x := by
  simp only [DiskProj]
  have hxnorm : ‖x - p‖ = r := by rwa [mem_sphere, dist_eq_norm] at hxs
  rw [hxnorm, div_self (ne_of_gt hr), one_smul]
  abel

-- ============================================================================
-- Section 7: Main assembly — contradiction from fixed-point-free map
-- ============================================================================

/-- The core contradiction: if g : closedBall → closedBall is continuous,
    avoids p (the center of the ball), and fixes sphere points,
    then DiskProj ∘ g gives a retraction closedBall → sphere,
    contradicting no_retraction_closedBall_sphere_general.

    Mizar: jordan.miz Lm15 uses DiskProj(p,r,p) ∘ f, then RotateCircle.
    We simplify: DiskProj ∘ g is already a retraction. -/
lemma brouwer_contradiction_from_avoiding_map
    (p : E2) (r : ℝ) (hr : 0 < r)
    (g : closedBall p r → closedBall p r)
    (hg_cont : Continuous g)
    (hg_avoid : ∀ x, (g x : E2) ≠ p)
    (hg_fix : ∀ x : closedBall p r, (x : E2) ∈ sphere p r → (g x : E2) = x) :
    False := by
  -- Compose DiskProj with g to get a retraction closedBall → sphere
  let h : closedBall p r → E2 := fun x =>
    DiskProj p r (g x : E2) (hg_avoid x)
  -- h maps to sphere
  have hh_sphere : ∀ x, h x ∈ sphere p r := fun x =>
    DiskProj_mem_sphere p r hr _ (hg_avoid x)
  -- h fixes sphere points
  have hh_fix : ∀ x : closedBall p r, (x : E2) ∈ sphere p r → h x = x := by
    intro x hx
    simp only [h]
    have hgx_sphere : (g x : E2) ∈ sphere p r := by rw [hg_fix x hx]; exact hx
    rw [DiskProj_fix_sphere p r hr _ (hg_avoid x) hgx_sphere]
    exact hg_fix x hx
  -- h is continuous (DiskProj formula composed with continuous g)
  have hh_cont : Continuous h := by
    simp only [h, DiskProj]
    apply continuous_const.add
    apply Continuous.smul
    · apply Continuous.div continuous_const
      · exact (continuous_norm.comp
          ((continuous_subtype_val.comp hg_cont).sub continuous_const))
      · intro x; exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hg_avoid x))
    · exact (continuous_subtype_val.comp hg_cont).sub continuous_const
  exact no_retraction_closedBall_sphere_general p r hr h hh_cont hh_sphere hh_fix

-- ============================================================================
-- Section 8: Enclosing everything in a ball
-- ============================================================================

/-- A compact curve C and a bounded component P can be enclosed in a ball. -/
lemma compact_curve_in_ball (C : Set E2) (hCcompact : IsCompact C) (p : E2) :
    ∃ r : ℝ, 0 < r ∧ C ⊆ ball p r := by
  have hCbdd : Bornology.IsBounded C := hCcompact.isBounded
  rw [Metric.isBounded_iff_subset_ball p] at hCbdd
  obtain ⟨r, hr⟩ := hCbdd
  exact ⟨max r 1, lt_max_of_lt_right one_pos,
    hr.trans (ball_subset_ball (le_max_left r 1))⟩

/-- A simple closed curve in E2 has empty interior: every point of C is in
    the closure of Cᶜ. This follows because C ≅ S¹ is 1-dimensional and
    E2 is 2-dimensional. -/
lemma scc_empty_interior (C : Set E2) (hC : IsSimpleClosedCurve C) (x : E2)
    (hx : x ∈ C) : x ∈ closure Cᶜ := by
  -- A simple closed curve is 1-dimensional, so has empty interior in ℝ².
  -- Proof by contrapositive using jordan6_47.
  by_contra h_not_closure
  -- x ∉ closure Cᶜ means ∃ neighborhood U of x disjoint from Cᶜ, i.e., U ⊆ C
  rw [mem_closure_iff_nhds] at h_not_closure
  -- ¬∀ U ∈ 𝓝 x, U ∩ Cᶜ ≠ ∅ ↔ ∃ U ∈ 𝓝 x, U ∩ Cᶜ = ∅
  rw [not_forall] at h_not_closure
  obtain ⟨U, h_disj⟩ := h_not_closure
  rw [not_imp] at h_disj
  obtain ⟨hU_nhds, h_disj⟩ := h_disj
  
  -- Convert the disjointness condition to U ⊆ C
  simp only [Set.inf_eq_inter, Set.bot_eq_empty, not_exists] at h_disj
  have hU_C : U ⊆ C := fun y hy => by
    by_contra hyC
    exact h_disj y ⟨hy, hyC⟩
  
  -- Extract a metric ball from the neighborhood
  obtain ⟨ε, hε, hball_U⟩ := Metric.nhds_basis_ball.mem_iff.mp hU_nhds
  have hball_C : ball x ε ⊆ C := fun y hy => hU_C y (hball_U hy)
  
  -- Pick two distinct points at distance ε/4 in opposite horizontal directions
  set p₁ := x + (ε / 4, (0 : ℝ)) with hp₁_def
  set p₂ := x + (-(ε / 4), (0 : ℝ)) with hp₂_def
  
  -- Both are in the ball
  have hp₁_mem : p₁ ∈ ball x ε := by
    rw [Metric.mem_ball]; simp only [hp₁_def, E2.dist_eq]; norm_num; linarith
  
  have hp₂_mem : p₂ ∈ ball x ε := by
    rw [Metric.mem_ball]; simp only [hp₂_def, E2.dist_eq]; norm_num; linarith
  
  have hp₁_C : p₁ ∈ C := hball_C hp₁_mem
  have hp₂_C : p₂ ∈ C := hball_C hp₂_mem
  
  -- They are distinct
  have hp_ne : p₁ ≠ p₂ := by
    intro h; simp only [hp₁_def, hp₂_def] at h; norm_num at h
  
  -- The punctured ball is preconnected (rank > 1 in ℝ²)
  have h_punc_pre : IsPreconnected (ball x (ε / 3) \ {x}) :=
    isPreconnected_compl_singleton isPreconnected_ball
  
  -- The punctured ball is contained in C \ {p₁, p₂}
  have h_subset : ball x (ε / 3) \ {x} ⊆ C \ {p₁, p₂} := by
    intro y ⟨hy_ball, hy_ne⟩
    refine ⟨hball_C (Metric.ball_subset_ball (by linarith) hy_ball), ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · intro h; exact hy_ne (h ▸ rfl)
    · intro h; exact hy_ne (h ▸ rfl)
  
  -- But jordan6_47 says C \ {p₁, p₂} is disconnected
  have h_disc : ¬IsPreconnected (C \ {p₁, p₂}) :=
    jordan6_47 C hC p₁ p₂ hp₁_C hp₂_C hp_ne
  exfalso
  have : IsPreconnected (C \ {p₁, p₂}) := isPreconnected_of_subset h_punc_pre h_subset
  exact h_disc this

-- ============================================================================
-- Section 9: Main theorem — scc_component_closure
-- ============================================================================

/-- Every point of a simple closed curve C is in the closure of each maximal
  connected component P of Cᶜ.
  Mizar: Lm15 (jordan.miz lines 3823–3918).

  The proof proceeds by contradiction: if c ∈ C \ closure P, then frontier P
  is a proper closed subset of C, so the Borsuk retraction argument produces a
  fixed-point-free self-map of a disk, contradicting Brouwer FPT.

  This is the key lemma used in jordan_component_frontier to establish
  frontier P = C. -/
theorem scc_component_closure_of_jordan (C : Set E2) (hC : IsSimpleClosedCurve C)
    (P : Set E2) (hPpre : IsPreconnected P) (hPne : P.Nonempty) (hPsub : P ⊆ Cᶜ)
    (hPmax : ∀ Q, IsPreconnected Q → P ⊆ Q → Q ⊆ Cᶜ → Q = P)
    (hPproper : P ≠ Cᶜ)
    (c : E2) (hc : c ∈ C) : c ∈ closure P := by
  -- Step 0: C is compact and closed
  obtain ⟨f, hfinj, hfcont, hfrange⟩ := hC
  have hCcompact : IsCompact C := hfrange ▸ (isCompact_range hfcont)
  have hCclosed : IsClosed C := hCcompact.isClosed
  -- P is open (component of open set Cᶜ in locally connected E2)
  have hPopen := component_open_in_plane C hCclosed P hPpre hPne hPsub hPmax
  -- Assume c ∉ closure P for contradiction
  by_contra hc_not
  -- frontier P ⊆ C
  have hfrontC := frontier_component_subset_curve C hCclosed P hPopen hPpre hPne hPsub hPmax
  -- c ∉ frontier P (since frontier P ⊆ closure P and c ∉ closure P)
  have hc_not_front : c ∉ frontier P := fun hcf => hc_not (frontier_subset_closure hcf)
  -- frontier P ⊊ C (since c ∈ C \ frontier P)
  have hfrontNe : frontier P ≠ C := fun heq => hc_not_front (heq ▸ hc)
  -- frontier P is closed
  have hfrontClosed : IsClosed (frontier P) := isClosed_frontier
  -- Step 1: frontier P is nonempty (otherwise P is clopen, contradicting E2 connected)
  have hfrontNe' : (frontier P).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hPclopen : IsClopen P := isClopen_iff_frontier_eq_empty.mpr hempty
    have hPuniv : P = univ := hPclopen.eq_univ hPne
    exact absurd hc (hPsub (hPuniv ▸ mem_univ c))
  -- Step 2: Arc containment (BORSUK_4:59) — frontier P ⊆ A ⊆ C, A ≅ [0,1]
  obtain ⟨A, hfrontA, hAC, hAclosed, a₁, a₂, hAarc, _⟩ :=
    proper_closed_subset_scc_in_arc C ⟨f, hfinj, hfcont, hfrange⟩
      (frontier P) hfrontC hfrontClosed hfrontNe
  -- Step 3: Case split on whether P is bounded
  by_cases hPbdd : Bornology.IsBounded P
  · -- ===== BOUNDED CASE (Mizar Lm13) =====
    -- Enclose C ∪ P in a ball centered at p₀ ∈ P
    have ⟨p₀, hp₀⟩ := hPne
    -- P ∪ C is bounded
    have hPCbdd : Bornology.IsBounded (P ∪ C) := hPbdd.union hCcompact.isBounded
    rw [Metric.isBounded_iff_subset_ball p₀] at hPCbdd
    obtain ⟨r₀, hPCball⟩ := hPCbdd
    set r := max r₀ 1 with hr_def
    have hr : 0 < r := lt_max_of_lt_right one_pos
    have hPball : P ⊆ ball p₀ r :=
      (subset_union_left.trans hPCball).trans (ball_subset_ball (le_max_left _ _))
    have hCball : C ⊆ ball p₀ r :=
      (subset_union_right.trans hPCball).trans (ball_subset_ball (le_max_left _ _))
    have hAball : A ⊆ closedBall p₀ r :=
      fun x hx => ball_subset_closedBall (hCball (hAC hx))
    -- Step 4: Retraction R : closedBall → A with R|_A = id (Lm12)
    have hAne : A.Nonempty := hfrontNe'.mono hfrontA
    obtain ⟨R, hRcont, hRretract⟩ :=
      arc_retraction_in_disk p₀ r hr A hAclosed hAball hAne ⟨hAarc, trivial⟩
    -- Step 5: Pasting (Lm13)
    obtain ⟨g, hg_cont, hg_avoid, hg_fix⟩ :=
      pasting_to_punctured_disk p₀ r hr C hCclosed hCball P hPopen hPpre hPne hPsub hp₀
        hPmax hPball A hAC hAclosed hfrontA R hRcont hRretract
    -- Step 6: Contradiction via Brouwer
    exact brouwer_contradiction_from_avoiding_map p₀ r hr g hg_cont hg_avoid hg_fix
  · -- ===== UNBOUNDED CASE (Mizar Lm14) =====
    -- P ⊊ Cᶜ: a simple closed curve in E2 has empty interior, so
    -- if P = Cᶜ then frontier P = C, contradicting hfrontNe.
    have hP_ne_Cc : P ≠ Cᶜ := hPproper
    -- ∃ q ∈ Cᶜ \ P
    obtain ⟨q, hqCc, hq_not_P⟩ : ∃ q, q ∈ Cᶜ ∧ q ∉ P :=
      Set.exists_of_ssubset (lt_of_le_of_ne hPsub hP_ne_Cc)
    -- Enclose C in a ball centered at q
    obtain ⟨r₀, hr₀, hCball₀⟩ := compact_curve_in_ball C hCcompact q
    -- P unbounded → ∃ u ∈ P with dist u q > r₀
    have hP_not_sub_ball : ¬(P ⊆ Metric.closedBall q r₀) := by
      intro h
      exact hPbdd (Metric.isBounded_closedBall.subset h)
    obtain ⟨u, huP, hu_not_ball⟩ := Set.not_subset.mp hP_not_sub_ball
    have hu_far : r₀ < dist u q := by
      rwa [Metric.mem_closedBall, not_le] at hu_not_ball
    -- Set r = dist u q > r₀
    set r := dist u q with hr_def
    have hr : 0 < r := lt_trans hr₀ hu_far
    -- C ⊆ ball(q, r₀) ⊆ ball(q, r)
    have hCball : C ⊆ ball q r :=
      hCball₀.trans (ball_subset_ball hu_far.le)
    -- u ∈ sphere(q, r)
    have hu_sphere : u ∈ sphere q r := mem_sphere.mpr rfl
    -- sphere(q, r) ⊆ Cᶜ (since C ⊆ ball(q, r) and sphere ∩ ball = ∅)
    have hsphere_Cc : sphere q r ⊆ Cᶜ := by
      intro x hx hxC
      exact absurd (hCball hxC) (Metric.mem_ball.not.mpr (not_lt.mpr (mem_sphere.mp hx).ge))
    -- sphere(q, r) preconnected (rank E2 ≥ 2)
    have hsphere_pre : IsPreconnected (sphere q r) := by
      have hrank : 1 < Module.rank ℝ E2 := by
        have : Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.rank ℝ (Fin 2 → ℝ) :=
          LinearEquiv.rank_eq (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv
        rw [this, rank_pi]
        simp [Module.rank_self, Cardinal.sum_const]
      exact isPreconnected_sphere hrank q r
    -- sphere meets P (at u)
    -- sphere ∪ P preconnected
    have hSP_pre : IsPreconnected (sphere q r ∪ P) :=
      hsphere_pre.union' (by rw [inter_comm]; exact ⟨u, huP, hu_sphere⟩) hPpre
    -- sphere ∪ P ⊆ Cᶜ
    have hSP_Cc : sphere q r ∪ P ⊆ Cᶜ := union_subset hsphere_Cc hPsub
    -- By maximality: sphere ∪ P = P → sphere ⊆ P
    have hsphere_P : sphere q r ⊆ P := by
      have := hPmax (sphere q r ∪ P) hSP_pre subset_union_right hSP_Cc
      intro x hx; exact this ▸ Or.inl hx
    -- A ⊆ closedBall(q, r)
    have hAball : A ⊆ closedBall q r :=
      fun x hx => ball_subset_closedBall (hCball (hAC hx))
    -- Step 4: Retraction
    have hAne : A.Nonempty := hfrontNe'.mono hfrontA
    obtain ⟨R, hRcont, hRretract⟩ :=
      arc_retraction_in_disk q r hr A hAclosed hAball hAne ⟨hAarc, trivial⟩
    -- Step 5: Pasting (Lm14)
    obtain ⟨g, hg_cont, hg_avoid, hg_fix⟩ :=
      pasting_to_punctured_disk_unbounded q r hr C hCclosed hCball P hPopen hPpre hPne
        hPsub hqCc hq_not_P hPmax hsphere_P A hAC hAclosed hfrontA R hRcont hRretract
    -- Step 6: Contradiction via Brouwer
    exact brouwer_contradiction_from_avoiding_map q r hr g hg_cont hg_avoid hg_fix

end
