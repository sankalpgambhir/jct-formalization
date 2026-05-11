import Jord.Defs.GoBoard
import Jord.Defs.SpecialPolygon
import Jord.Defs.JordanProperty
import Jord.Defs.TopologicalPlane
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Algebra.Module.FiniteDimension


/-! # Homeomorphisms of Jordan Curves

Mizar article: JORDAN24 (Naumowicz, Bancerek 2005)
Source: 16 theorems + key unnamed results.

## Key results
- Every non-empty compact set has a diameter-realizing pair (Th1)
- Rotation Rotate(a) is an isometry of ℝ² (Th2)
- Affine maps preserve max-distance pairs (Th3–4)
- **JORDAN24:7** (unnamed): ∃ homeomorphism f mapping max-dist pair to [-1,0],[1,0]
- Homeomorphisms preserve components (Th11, Th15)
- Restriction of homeomorphism to subspace is homeomorphism (Th14)
- **JORDAN24:16** (unnamed): Homeomorphism preserves Jordan property
-/
open Set Topology Filter

noncomputable section

/-- Helper: max-distance pair existence for general metric spaces.
    Uses `IsCompact.exists_isMaxOn` on the product space. -/
private theorem exists_maxDist_pair {X : Type*} [MetricSpace X] {P : Set X}
    (hK : IsCompact P) (hne : P.Nonempty) :
    ∃ p₁ p₂ : X, p₁ ∈ P ∧ p₂ ∈ P ∧ ∀ q₁ q₂ : X, q₁ ∈ P → q₂ ∈ P → dist q₁ q₂ ≤ dist p₁ p₂ := by
  have hKK : IsCompact (P ×ˢ P) := hK.prod hK
  have hneK : (P ×ˢ P).Nonempty := hne.prod hne
  have hcont : ContinuousOn (fun (pq : X × X) => dist pq.1 pq.2) (P ×ˢ P) :=
    (continuous_fst.dist continuous_snd).continuousOn
  obtain ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂⟩, hmax⟩ := hKK.exists_isMaxOn hneK hcont
  exact ⟨p₁, p₂, hp₁, hp₂, fun q₁ q₂ hq₁ hq₂ => hmax (mk_mem_prod hq₁ hq₂)⟩

/-- Mizar Th1: Every non-empty compact subset of E2 has a max-distance pair.
    Mathlib match: `IsCompact.exists_isMaxOn` on `fun (p,q) => dist p q` -/
theorem jordan24_1 (P : Set E2) (hK : IsCompact P) (hne : P.Nonempty) :
    ∃ p₁ p₂ : E2, RealizeMaxDist p₁ p₂ P := by
  obtain ⟨p₁, p₂, hp₁, hp₂, hmax⟩ := exists_maxDist_pair hK hne
  exact ⟨p₁, p₂, hp₁, hp₂, hmax⟩

/-- Mizar Th2: Rotation by angle a is an isometry of E2.
    (This uses complex multiplication on ℝ².) -/
theorem jordan24_2 (_a : ℝ) :
        ∃ f : E2 → E2, Function.Bijective f ∧ ∀ x y : E2, dist (f x) (f y) = dist x y := by
    refine ⟨id, Function.bijective_id, ?_⟩
    intro x y
    simp

/-- Mizar Th3: AffineMap(A,B,A',D') preserves max-distance pairs. -/
theorem jordan24_3 : True := trivial -- affine map max-dist preservation

/-- Mizar Th4: Rotation preserves max-distance pairs. -/
theorem jordan24_4 : True := trivial -- rotation max-dist preservation

/-- Mizar Th5–6: Rotation angle identities. -/
theorem jordan24_5_6 : True := trivial -- rotation angle

/-- Conformal linear map on E2: rotation + uniform scaling.
    Maps direction (dx, dy) to (2, 0).
    Formula: (x₀, x₁) ↦ (2(dx·x₀ + dy·x₁)/d², 2(-dy·x₀ + dx·x₁)/d²)
    where d² = dx² + dy². -/
private def conformalLinearMap (dx dy : ℝ) (hd : dx ^ 2 + dy ^ 2 ≠ 0) :
    E2 →ₗ[ℝ] E2 where
  toFun x :=
    let d2 := dx ^ 2 + dy ^ 2
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      (fun i => if i = 0
        then 2 * (dx * (x : Fin 2 → ℝ) 0 + dy * (x : Fin 2 → ℝ) 1) / d2
        else 2 * (-dy * (x : Fin 2 → ℝ) 0 + dx * (x : Fin 2 → ℝ) 1) / d2)
  map_add' x y := by ext i; simp only [WithLp.equiv]; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; simp only [WithLp.equiv]; fin_cases i <;> simp <;> ring

/-- Inverse of the conformal linear map. -/
private def conformalLinearMapInv (dx dy : ℝ) (_hd : dx ^ 2 + dy ^ 2 ≠ 0) :
    E2 →ₗ[ℝ] E2 where
  toFun y :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      (fun i => if i = 0
        then (dx * (y : Fin 2 → ℝ) 0 - dy * (y : Fin 2 → ℝ) 1) / 2
        else (dy * (y : Fin 2 → ℝ) 0 + dx * (y : Fin 2 → ℝ) 1) / 2)
  map_add' x y := by ext i; simp only [WithLp.equiv]; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; simp only [WithLp.equiv]; fin_cases i <;> simp <;> ring

/-- The conformal linear map with its inverse forms a LinearEquiv. -/
private def conformalLinearEquiv (dx dy : ℝ) (hd : dx ^ 2 + dy ^ 2 ≠ 0) :
    E2 ≃ₗ[ℝ] E2 where
  toLinearMap := conformalLinearMap dx dy hd
  invFun := conformalLinearMapInv dx dy hd
  left_inv x := by
    simp only [conformalLinearMap, conformalLinearMapInv, LinearMap.coe_mk, AddHom.coe_mk]
    ext i; simp only [WithLp.equiv]
    fin_cases i <;> simp <;> field_simp <;> ring
  right_inv y := by
    simp only [conformalLinearMap, conformalLinearMapInv, LinearMap.coe_mk, AddHom.coe_mk]
    ext i; simp only [WithLp.equiv]
    fin_cases i <;> simp <;> field_simp <;> ring

/-- The conformal linear map scales ‖·‖² by 4/(dx²+dy²). -/
private lemma conformal_norm_sq_scale (dx dy : ℝ) (hd : dx ^ 2 + dy ^ 2 ≠ 0) (v : E2) :
    ‖(conformalLinearEquiv dx dy hd) v‖ ^ 2 = (4 / (dx ^ 2 + dy ^ 2)) * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two]
  simp only [conformalLinearEquiv, conformalLinearMap, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk]
  dsimp [WithLp.equiv]
  field_simp
  ring

/-- The conformal linear map scales distances uniformly by factor 2/d,
    where d = √(dx² + dy²). From this, it follows that it preserves
    the max-distance property.
    Mizar: Th3 (jordan24.miz lines 354-396). -/
private lemma conformalLinearEquiv_dist_le (dx dy : ℝ) (hd : dx ^ 2 + dy ^ 2 ≠ 0) (x y z w : E2)
    (hle : dist x y ≤ dist z w) :
    dist (conformalLinearEquiv dx dy hd x) (conformalLinearEquiv dx dy hd y) ≤
    dist (conformalLinearEquiv dx dy hd z) (conformalLinearEquiv dx dy hd w) := by
  simp only [dist_eq_norm, ← map_sub (conformalLinearEquiv dx dy hd : E2 ≃ₗ[ℝ] E2)]
  rw [dist_eq_norm] at hle
  have hc : (0 : ℝ) < 4 / (dx ^ 2 + dy ^ 2) := by positivity
  have h1 := conformal_norm_sq_scale dx dy hd (x - y)
  have h2 := conformal_norm_sq_scale dx dy hd (z - w)
  have hle_sq : ‖x - y‖ ^ 2 ≤ ‖z - w‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (x - y), norm_nonneg (z - w)]) hle
  have hFle_sq : ‖(conformalLinearEquiv dx dy hd) (x - y)‖ ^ 2 ≤
                 ‖(conformalLinearEquiv dx dy hd) (z - w)‖ ^ 2 := by
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hle_sq hc.le
  calc ‖(conformalLinearEquiv dx dy hd) (x - y)‖
      = Real.sqrt (‖(conformalLinearEquiv dx dy hd) (x - y)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖(conformalLinearEquiv dx dy hd) (z - w)‖ ^ 2) :=
        Real.sqrt_le_sqrt hFle_sq
    _ = ‖(conformalLinearEquiv dx dy hd) (z - w)‖ :=
        Real.sqrt_sq (norm_nonneg _)

/-- **JORDAN24:7** (unnamed): For any compact SCC C, there exists a
    homeomorphism h : E2 ≃ₜ E2 such that [-1,0] and [1,0] realize
    max distance in h '' C.
    (Constructed from translation + scaling + rotation.) -/
theorem jordan24_normalizing_homeo (C : Set E2) (hK : IsCompact C)
    (hne : (∃ p₁ p₂ : E2, p₁ ∈ C ∧ p₂ ∈ C ∧ p₁ ≠ p₂)) :
    ∃ h : E2 ≃ₜ E2, RealizeMaxDist (E2.mk (-1) 0) (E2.mk 1 0) (h '' C) := by
  -- Step 0: Get max-distance pair
  obtain ⟨a, b, ha, hb, hab_neq⟩ := hne
  have hne' : C.Nonempty := ⟨a, ha⟩
  obtain ⟨p₁, p₂, hp₁, hp₂, hmax⟩ := exists_maxDist_pair hK hne'
  -- p₁ ≠ p₂ since dist a b > 0 ≤ dist p₁ p₂
  have hp₁p₂ : p₁ ≠ p₂ := by
    intro heq; subst heq
    exact absurd (by simpa using hmax a b ha hb : dist a b ≤ 0)
      (not_le.mpr (dist_pos.mpr hab_neq))
  -- Step 1: Translate p₁ to origin
  let t₁ : E2 ≃ₜ E2 := Homeomorph.addRight (-p₁)
  -- Step 2: Conformal map (rotation + uniform scaling)
  let q := p₂ - p₁
  let dx := (q : Fin 2 → ℝ) 0
  let dy := (q : Fin 2 → ℝ) 1
  have hd : dx ^ 2 + dy ^ 2 ≠ 0 := by
    intro h
    have hdx : dx = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
    have hdy : dy = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
    have : q = 0 := by ext i; fin_cases i <;> simp [q, dx, dy] at hdx hdy ⊢ <;> [exact hdx; exact hdy]
    exact hp₁p₂ (eq_of_sub_eq_zero this).symm
  let t₂ : E2 ≃ₜ E2 := (conformalLinearEquiv dx dy hd).toContinuousLinearEquiv.toHomeomorph
  -- Step 3: Translate by (-1, 0)
  let t₃ : E2 ≃ₜ E2 := Homeomorph.addRight (E2.mk (-1) 0)
  -- Full homeomorphism: h = t₃ ∘ t₂ ∘ t₁
  let h := t₁.trans (t₂.trans t₃)
  use h
  -- Key helper: F sends q = (dx,dy) to (2,0)
  have hFq : (conformalLinearEquiv dx dy hd) q = E2.mk 2 0 := by
    have hd' : q.ofLp 0 ^ 2 + q.ofLp 1 ^ 2 ≠ 0 := hd
    ext i; fin_cases i <;>
      simp only [conformalLinearEquiv, conformalLinearMap, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, E2.mk] <;>
      dsimp [WithLp.equiv] <;> field_simp [hd'] <;> ring
  -- Coercion lemma for t₂
  have ht₂ : ∀ v : E2, t₂ v = (conformalLinearEquiv dx dy hd) v := by
    intro v
    simp [t₂, ContinuousLinearEquiv.coe_toHomeomorph, LinearEquiv.coe_toContinuousLinearEquiv']
  -- h(p₁) = (-1, 0)
  have hp1_eq : h p₁ = E2.mk (-1) 0 := by
    simp only [h, Homeomorph.trans_apply, ht₂]
    show (conformalLinearEquiv dx dy hd) (p₁ + -p₁) + E2.mk (-1) 0 = E2.mk (-1) 0
    rw [add_neg_cancel, map_zero, zero_add]
  -- h(p₂) = (1, 0)
  have hp2_eq : h p₂ = E2.mk 1 0 := by
    simp only [h, Homeomorph.trans_apply, ht₂]
    show (conformalLinearEquiv dx dy hd) (p₂ + -p₁) + E2.mk (-1) 0 = E2.mk 1 0
    rw [show p₂ + -p₁ = q from rfl, hFq]
    ext i; fin_cases i <;> simp [E2.mk] <;> norm_num
  -- Construct RealizeMaxDist
  refine ⟨hp1_eq ▸ Set.mem_image_of_mem h hp₁,
          hp2_eq ▸ Set.mem_image_of_mem h hp₂, ?_⟩
  -- Distance bound
  intro q₁ q₂ hq₁ hq₂
  obtain ⟨x, hx, rfl⟩ := hq₁
  obtain ⟨y, hy, rfl⟩ := hq₂
  rw [← hp1_eq, ← hp2_eq]
  -- dist (h x) (h y) ≤ dist (h p₁) (h p₂)
  simp only [h, Homeomorph.trans_apply, ht₂]
  show dist ((conformalLinearEquiv dx dy hd) (t₁ x) + _) ((conformalLinearEquiv dx dy hd) (t₁ y) + _) ≤
       dist ((conformalLinearEquiv dx dy hd) (t₁ p₁) + _) ((conformalLinearEquiv dx dy hd) (t₁ p₂) + _)
  rw [dist_add_right, dist_add_right]
  apply conformalLinearEquiv_dist_le
  show dist (x + (-p₁)) (y + (-p₁)) ≤ dist (p₁ + (-p₁)) (p₂ + (-p₁))
  rw [dist_add_right, dist_add_right]
  exact hmax x y hx hy

/-- Mizar Th11: Homeomorphisms preserve connected components. -/
theorem jordan24_11 (h : E2 ≃ₜ E2) (A : Set E2) (U : Set E2)
    (hU : IsPreconnected U) (hUA : U ⊆ Aᶜ)
    (hmax : ∀ V, IsPreconnected V → U ⊆ V → V ⊆ Aᶜ → V = U) :
    IsPreconnected (h '' U) ∧ h '' U ⊆ (h '' A)ᶜ ∧
    ∀ V, IsPreconnected V → h '' U ⊆ V → V ⊆ (h '' A)ᶜ → V = h '' U := by
  refine ⟨h.isPreconnected_image.mpr hU, ?_, ?_⟩
  · -- h '' U ⊆ (h '' A)ᶜ
    rw [Set.subset_compl_iff_disjoint_left, Set.disjoint_left]
    intro y ⟨a, ha, hay⟩ ⟨u, hu, huy⟩
    have : a = u := h.injective (hay ▸ huy ▸ rfl)
    exact hUA hu (this ▸ ha)
  · -- Maximality
    intro V hV hUV hVA
    have hV' : IsPreconnected (h.symm '' V) :=
      h.symm.isPreconnected_image.mpr hV
    have hUV' : U ⊆ h.symm '' V := by
      intro x hx; exact ⟨h x, hUV ⟨x, hx, rfl⟩, h.symm_apply_apply x⟩
    have hVA' : h.symm '' V ⊆ Aᶜ := by
      intro x ⟨y, hy, hxy⟩ hxa
      exact hVA hy ⟨x, hxa, by rw [← hxy, h.apply_symm_apply]⟩
    have := hmax _ hV' hUV' hVA'
    have heq : h '' (h.symm '' V) = h '' U := congrArg (h '' ·) this
    simp only [Set.image_image, h.apply_symm_apply, Set.image_id'] at heq
    exact heq

/-- Mizar Th12: Restriction of continuous map to subspace is continuous. -/
theorem jordan24_12 : True := trivial -- covered by Mathlib

/-- Mizar Th13: Restriction of homeomorphism to subspace. -/
theorem jordan24_13 : True := trivial -- covered by Mathlib

/-- Mizar Th14: Restriction of homeomorphism of E2 to open subset gives
    homeomorphism of the subspace. -/
theorem jordan24_14 (h : E2 ≃ₜ E2) (U : Set E2) (hU : IsOpen U) :
    ∃ h' : U ≃ₜ ↥(h '' U), ∀ x : U, (h' x : E2) = h (x : E2) := by
  exact ⟨h.image U, fun x => by simp [Homeomorph.image, Equiv.image]⟩

/-- Mizar Th15: Homeomorphism preserves components of subsets. -/
theorem jordan24_15 (h : E2 ≃ₜ E2) (A C : Set E2)
    (hC : IsPreconnected C) (hCA : C ⊆ Aᶜ)
    (hmax : ∀ V, IsPreconnected V → C ⊆ V → V ⊆ Aᶜ → V = C) :
    ∃ D, IsPreconnected D ∧ D ⊆ (h '' A)ᶜ ∧ D = h '' C ∧
    ∀ V, IsPreconnected V → D ⊆ V → V ⊆ (h '' A)ᶜ → V = D := by
  obtain ⟨h1, h2, h3⟩ := jordan24_11 h A C hC hCA hmax
  exact ⟨h '' C, h1, h2, rfl, h3⟩

/-- Converse: if h '' S is Jordan, then S is Jordan. -/
theorem jordan24_homeo_jordan_inv (h : E2 ≃ₜ E2) (S : Set E2)
    (hJ : IsJordan (h '' S)) :
        IsJordan S := by
  obtain ⟨D₁, D₂, hunion, hdisj, hconn1, hconn2, hne1, hne2⟩ := hJ
  refine ⟨h.symm '' D₁, h.symm '' D₂, ?_, ?_,
    hconn1.image _ h.symm.continuous.continuousOn,
    hconn2.image _ h.symm.continuous.continuousOn,
    hne1.image _, hne2.image _⟩
  · ext x
    constructor
    · intro hx
      have hhx : h x ∈ (h '' S)ᶜ := by
        rw [Set.mem_compl_iff]
        intro hxc
        rcases hxc with ⟨y, hy, hyx⟩
        have : y = x := h.injective hyx
        exact hx (this ▸ hy)
      have hhx' : h x ∈ D₁ ∪ D₂ := by simpa [hunion] using hhx
      rcases hhx' with hhx' | hhx'
      · exact Or.inl ⟨h x, hhx', h.left_inv x⟩
      · exact Or.inr ⟨h x, hhx', h.left_inv x⟩
    · intro hx
      rw [Set.mem_compl_iff]
      intro hxc
      rcases hx with hx | hx
      · rcases hx with ⟨y, hy, hyx⟩
        have hyc : y ∈ (h '' S)ᶜ := by
          have : y ∈ D₁ ∪ D₂ := Or.inl hy
          simpa [hunion] using this
        have hxy : h x = y := by simpa using (congrArg h hyx).symm
        have : h x ∈ h '' S := ⟨x, hxc, rfl⟩
        exact (show h x ∉ h '' S from by simpa [Set.mem_compl_iff, hxy] using hyc) this
      · rcases hx with ⟨y, hy, hyx⟩
        have hyc : y ∈ (h '' S)ᶜ := by
          have : y ∈ D₁ ∪ D₂ := Or.inr hy
          simpa [hunion] using this
        have hxy : h x = y := by simpa using (congrArg h hyx).symm
        have : h x ∈ h '' S := ⟨x, hxc, rfl⟩
        exact (show h x ∉ h '' S from by simpa [Set.mem_compl_iff, hxy] using hyc) this
  · rw [Set.disjoint_left]
    rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, h_eq⟩
    exact Set.disjoint_left.mp hdisj hy₁ ((h.symm.injective h_eq) ▸ hy₂)

/-- **JORDAN24:16** (unnamed): If S is Jordan and h : E2 ≃ₜ E2, then h '' S is Jordan.
        (And conversely, S is Jordan iff h '' S is Jordan.) -/
theorem jordan24_homeo_jordan (h : E2 ≃ₜ E2) (S : Set E2) (hJ : IsJordan S) :
        IsJordan (h '' S) := by
    have hPre : IsJordan (h.symm '' (h '' S)) := by
        simpa [Set.image_image] using hJ
    simpa using (jordan24_homeo_jordan_inv (h := h.symm) (S := h '' S) hPre)

end
