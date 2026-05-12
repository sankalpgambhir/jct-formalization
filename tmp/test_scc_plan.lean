import Jord.Jordan

-- Test: ball minus a point is path-connected in E2 (dim ≥ 2)
-- Strategy: use that E2 \ {y} is path-connected, and ball is open convex.
-- Actually: ball \ {y} = ball ∩ {y}ᶜ.
-- {y}ᶜ is path-connected (isPathConnected_compl_singleton_of_one_lt_rank).
-- Ball is convex, open. But intersection of path-connected and convex isn't necessarily
-- path-connected.

-- Alternative: for p, q in ball(x,ε)\{y}, connect them:
-- Case 1: y not on segment [p,q]. Then segment stays in ball (convex) and avoids y.
-- Case 2: y on segment [p,q]. Find midpoint m off the line through p,q, in ball, ≠ y.
--   Then connect p-m-q, each segment avoids y (since m is off the line and y is on p-q line).

-- Actually, let me try a simpler approach.
-- In ℝⁿ with n ≥ 2, ball(x,ε)\{y} is path-connected.
-- Proof: We can connect any point p to the boundary sphere via a radial path.
-- Actually this doesn't help if y is on the radial path.

-- Simplest: use that in dim ≥ 2, any two distinct points in ball \ {y}
-- can be connected by an arc of a circle (or a broken line with 2 segments).

-- Let me try: for any p ∈ ball(x,ε) \ {y}, there exists q ∈ ball(x,ε) \ {y}
-- such that [x, q] and [q, p] both avoid y.
-- Since dim ≥ 2, the set of q with y ∈ [x,q] is a ray from x through y,
-- and similarly y ∈ [q,p] is a ray from p through y.
-- Two rays can't cover all of ball, so such q exists.

-- Actually simplest approach: parameterize by angle.
-- Or use: ball(x,ε) \ {y} deformation retracts to sphere(x, r) for some r,
-- and sphere is connected in dim ≥ 2.

-- I think the most Lean-friendly approach is:
-- 1. Show there exist two points a, b in ball(x,ε) \ {y} with [a,b] avoiding y
-- 2. For any p in ball(x,ε) \ {y}, either [p,a] or [p,b] avoids y
--    (because collinearity with y determines at most one direction)
-- 3. So p is connected to {a,b} which is connected. Done.

-- Actually let me just try to find if Mathlib has anything useful.

-- Check: punctured ball
#check @isPreconnected_sphere
-- isPreconnected_sphere : 1 < Module.rank ℝ E → ...
-- This gives sphere is preconnected in dim ≥ 2.

-- For ball minus point:
-- ball(x,ε) \ {y} = ⋃ (z ∈ sphere x (ε/2)), segment from z avoiding y?
-- This seems hard.

-- Let me try yet another approach to scc_empty_interior that avoids this entirely.

-- APPROACH: Use that C is compact with no isolated points (homeomorphic to S¹),
-- but has cardinality continuum. If interior C ≠ ∅, then C contains ball(x,ε).
-- But closedBall(x,ε/2) is homeomorphic to [0,1]², while C is homeomorphic to S¹.
-- closedBall(x,ε/2) ⊆ C, and the restriction of the homeomorphism C → S¹ to
-- closedBall gives an injective continuous map closedBall(x,ε/2) → S¹.
-- S¹ \ {pt} ≅ ℝ, so closedBall embeds into ℝ (if image avoids some point).
-- But closedBall in ℝ² has the property that removing ANY interior point disconnects it?
-- No, removing an interior point of a 2D disk doesn't disconnect it.

-- Wait: We have closedBall(x,ε/2) ⊆ C ≅ S¹.
-- The homeomorphism g : C → S¹ restricted to closedBall gives a continuous injection
-- closedBall → S¹. The image is compact. Pick a point not in the image (if possible)
-- to map to ℝ via stereographic. If the image = S¹, then closedBall(x,ε/2) ≅ S¹.
-- But closedBall is contractible (simply connected), S¹ is not. Contradiction!
-- Wait, we might not have π₁ in Mathlib.

-- SIMPLEST OF ALL: closedBall(x,ε/2) maps continuously bijectively into S¹.
-- Since both are compact Hausdorff, this is a homeomorphism onto its image.
-- The image is a compact subset K of S¹.
-- If K = S¹: closedBall ≅ S¹. But closedBall is contractible, S¹ is not.
--   Specifically, closedBall has the FPP (Brouwer), S¹ does NOT have the FPP
--   (rotation by 180° has no fixed point). But a homeomorphic copy would
--   preserve the FPP. So if closedBall ≅ S¹, S¹ would have the FPP. But it doesn't.
--   CAN WE SHOW S¹ DOESN'T HAVE FPP? Yes! The antipodal map x ↦ -x on S¹ ⊆ ℝ²
--   is continuous, fixed-point-free. So S¹ does not have the FPP.
--   closedBall has the FPP (Brouwer).
--   Homeomorphism preserves FPP.
--   So closedBall ≇ S¹. ✓

-- If K ⊊ S¹: K is a proper compact subset of S¹.
--   K contains the image of ball(x,ε/2) ∩ closedBall(x,ε/2) = ball(x,ε/2).
--   The image of ball(x,ε/2) under the embedding is open in K (homeomorphism on open set).
--   But K ⊆ S¹ and K is compact, so K ⊊ S¹.
--   Pick p ∈ S¹ \ K. Then K ⊆ S¹ \ {p} ≅ ℝ.
--   So closedBall(x,ε/2) embeds into ℝ (as compact subset of ℝ).
--   A compact subset of ℝ is bounded: K' ⊆ [a,b].
--   closedBall(x,ε/2) ≅ K' ⊆ [a,b].
--   K' contains an open interval (image of ball(x,δ) for small δ).
--   So closedBall(x,δ) embeds into (a',b') ⊆ ℝ.
--   closedBall(x,δ) has the FPP (Brouwer).
--   [a',b'] has the FPP (IVT). But a closed subinterval has the FPP too.
--   This doesn't give a contradiction...

-- BUT WAIT: closedBall(x,ε/2) ≅ K', and K' contains interior in ℝ (an open interval).
-- So K' has nonempty interior. closedBall in ℝ² has the Brouwer FPP.
-- If closedBall in ℝ² embeds into ℝ, then its image K' has the FPP.
-- K' is a compact subset of ℝ containing an interval [c,d].
-- Does K' have the FPP? Yes, since it's homeomorphic to closedBall(x,ε/2) which has FPP.
-- But [c,d] also has FPP (IVT). So no contradiction this way.

-- New idea: In case K ⊊ S¹, we have closedBall(x,ε/2) ⊆ C embeds into ℝ.
-- Take THREE points in ball(x,ε/2): a, b, c not collinear.
-- Remove b: closedBall(x,ε/2) \ {b} is connected (in ℝ², dim ≥ 2, same argument).
-- But the image of closedBall(x,ε/2) \ {b} in ℝ (minus image of b) is
-- [a',c'] \ {b'}, which is disconnected (if b' is between a' and c').
-- We can choose a,c so their images in ℝ are on opposite sides of b's image.
-- This contradicts the homeomorphism preserving connectedness.

-- Hmm, we'd need to choose a, b, c appropriately. Let me try yet again.

-- CLEANEST APPROACH using FPP:
-- Assume interior C ≠ ∅. Then ∃ ε > 0, closedBall(x, ε) ⊆ C.
-- g : C →≃ₜ S¹ (homeomorphism).
-- Case K = g(closedBall(x,ε)) = S¹:
--   closedBall(x,ε) ≅ S¹. Antipodal map on S¹ has no fixed point.
--   Transfer to closedBall: would give a fixed-point-free continuous self-map.
--   Contradicts Brouwer FPT. ✓
-- Case K ⊊ S¹:
--   closedBall(x,ε) ≅ K ⊊ S¹. K ⊆ S¹ \ {p} ≅ ℝ for some p.
--   So closedBall(x,ε) embeds into ℝ. Image is compact interval-like set.
--   Now: the MAP t ↦ t + diam(image) + 1 is fixed-point-free on ℝ.
--   Restrict to [a,b] (the image): t ↦ t + diam + 1 maps [a,b] to [a+d+1, b+d+1]
--   which is OUTSIDE [a,b]. So it's not a self-map.
--   Similarly, any translation on a bounded set isn't a self-map.
--   We need a fixed-point-free continuous self-map of a compact subset of ℝ.
--   But every continuous self-map of [a,b] has a fixed point (IVT).
--   AND: any compact K ⊆ ℝ with continuous f: K → K has a fixed point?
--   NO! Consider K = [0,1] ∪ [2,3] and f swapping them. f has no fixed point.
--   But closedBall(x,ε) IS connected, so K must be connected, hence an interval [a,b].
--   Every continuous f : [a,b] → [a,b] has a fixed point (IVT).
--   So K ≅ [a,b] has the FPP. This is consistent, no contradiction!

-- Hmm. So in case K ⊊ S¹, the FPP argument doesn't give a contradiction
-- because [a,b] also has the FPP.

-- BACK TO CONNECTIVITY ARGUMENT for case K ⊊ S¹:
-- closedBall(x,ε) ≅ K ⊆ [a,b] ⊆ ℝ (where K is a closed interval since it's
-- connected compact subset of ℝ).
-- So closedBall(x,ε) ≅ [a,b].
-- Remove a point c from interior of closedBall(x,ε) (not x):
-- closedBall(x,ε) \ {c} ... is this connected?
-- In ℝ², closedBall(x,ε) \ {c} where c ≠ x:
--   Yes, it's connected (path-connected: go around c in the 2D ball).
-- Under homeomorphism to [a,b], [a,b] \ {image of c} where image of c is interior:
--   [a,b] \ {d} for a < d < b is DISCONNECTED: [a,d) ∪ (d,b].
-- Connected maps to disconnected: CONTRADICTION with homeomorphism!

-- So the KEY sub-lemma is: closedBall(x,ε) \ {c} is connected
-- for c in the interior (or just c ≠ x, c ∈ closedBall).
-- More precisely: for c in ball(x,ε) (interior of closedBall),
-- closedBall(x,ε) \ {c} is connected in E2 (dim ≥ 2).

-- And: [a,b] \ {d} for a < d < b is NOT connected.

-- Both of these should be provable!

-- For the first: closedBall(x,ε) \ {c} for c ∈ ball(x,ε):
-- Every point p ∈ closedBall(x,ε) \ {c} can be connected to a point on
-- sphere(x,ε) (boundary) by a radial path. If the radial path from p to
-- the boundary hits c, go around c first.
-- Actually simpler: Use that sphere(x,ε) is connected (dim ≥ 2) and every
-- point of closedBall \ {c} can be connected to sphere(x,ε).

-- Or even simpler: closedBall \ {c} deformation retracts onto sphere ∪ (segment from c to boundary complement).

-- This is getting complicated. Let me just try to write the Lean proof
-- and see what works.

-- For the S¹ case (K = S¹), the FPP argument is clean:
-- 1. closedBall ≅ S¹
-- 2. Antipodal map -id on S¹ is continuous with no fixed point
-- 3. Transfer to closedBall: continuous self-map with no fixed point
-- 4. Contradicts Brouwer FPT

-- For K ⊊ S¹ case, the connectivity argument:
-- 1. closedBall(x,ε) ≅ K ⊆ S¹ \ {p} ≅ ℝ
-- 2. K connected compact in ℝ, so K = [a,b]
-- 3. Interior of closedBall maps to interior of [a,b] (= (a,b)) under homeomorphism
-- 4. Pick c ∈ ball(x,ε) with image d ∈ (a,b)
-- 5. [a,b] \ {d} is disconnected
-- 6. closedBall(x,ε) \ {c} is connected (need proof!)
-- 7. Homeomorphism preserves connectedness. Contradiction.

-- For step 6, let me use a simpler argument:
-- Pick any two points p₁, p₂ ∈ closedBall(x,ε) \ {c}.
-- We want to show they're in the same connected component.
-- Both p₁ and p₂ are in closedBall, and c is in ball (interior).
-- Since dim ≥ 2, we can find an affine line through p₁ that avoids c
-- and intersects sphere(x,ε), and similarly for p₂.
-- Then sphere(x,ε) is connected, so we can connect them.

-- Actually MUCH SIMPLER:
-- closedBall(x,ε) \ {c} ⊇ sphere(x,ε) which is connected.
-- For any p ∈ closedBall \ {c}, the segment [p, x + ε*(p-c)/‖p-c‖]
-- stays in closedBall and... no this isn't right.

-- I think the simplest proof is:
-- Pick any p ∈ closedBall(x,ε) \ {c} and show it path-connects to some
-- point on the boundary sphere.

-- For p on sphere: done (p is already on sphere).
-- For p in ball: the ray from c through p hits sphere at some point q.
--   The segment [p, q] is in closedBall (convex) and avoids c
--   (c is behind p on this ray). So p connects to q on sphere.

-- Wait, does [p,q] avoid c? The ray from c through p is c + t*(p-c) for t ≥ 0.
-- p corresponds to t=1. q is t = t₀ > 1 (further from c).
-- The segment [p,q] is t ∈ [1, t₀], so c = t=0 is NOT on this segment. ✓
-- And [p,q] ⊆ closedBall (since closedBall is convex and p,q ∈ closedBall). ✓

-- So every point in closedBall(x,ε) \ {c} connects to sphere(x,ε).
-- sphere(x,ε) is connected (dim ≥ 2).
-- Therefore closedBall(x,ε) \ {c} is connected. ✓

-- This is clean! But formalizing "ray from c through p hits sphere" needs some work.
-- Let me just take q to be the point on sphere closest to p in the direction p - c.
-- q = x + ε * (p - c) / ‖p - c‖ -- the point on sphere(x,ε) in direction p-c from c.
-- Wait, I want the point on sphere in direction p - c from x (center of ball):
-- Actually I want: q on sphere(x,ε) such that [p,q] avoids c and [p,q] ⊆ closedBall.

-- Simplest: q = x + ε * (p - c) / ‖p - c‖.
-- This is a point at distance ε from x, in the direction p - c.
-- Need: q ∈ sphere(x,ε): ‖q - x‖ = ε * ‖p-c‖/‖p-c‖ = ε. ✓ (if p ≠ c, which we assumed)
-- Need: [p,q] ⊆ closedBall: need to verify convex combination of p, q stays in closedBall.
--   p ∈ closedBall, q ∈ closedBall. Convex → done. ✓
-- Need: c ∉ [p,q]: c = (1-t)*p + t*q for some t ∈ [0,1]? Need to show this is impossible.
--   Hmm, this is the hard part and not obviously true for arbitrary c and this choice of q.

-- Let me use a different q. Take q = x + ε * (p - x) / ‖p - x‖ when p ≠ x
-- (radial projection of p to sphere). Then [p,q] is a radial segment.
-- c is at some other point. Does [p,q] avoid c?
-- Not necessarily: if c is on the ray from x through p, then c ∈ [p,q] or [x,p].

-- SIMPLEST POSSIBLE APPROACH: use dim ≥ 2 to find a direction orthogonal to p-c.
-- v ⊥ (p - c), ‖v‖ = 1. (Exists since dim ≥ 2.)
-- m = (p + c)/2 + δ*v for small δ. m is in ball(x,ε) and m ≠ c, m ≠ p.
-- Segment [p, m]: avoids c (since v component is δ, and c has v-component 0).
-- Wait, c might not have v-component 0 relative to this decomposition...

-- OK this is getting really tedious. Let me just write the Lean proof
-- with the overall structure and use sorry for the sub-lemma about
-- closedBall minus point being connected, then try to prove it.

-- Actually, I realize there's an EXTREMELY simple proof using what we have.

-- In the case K ⊊ S¹:
-- We showed closedBall(x,ε) ≅ [a,b].
-- closedBall(x,ε) contains ball(x,ε) which when mapped to [a,b] gives (a,b)
-- (open set in [a,b], hence (a,b) since it's connected).
-- So ball(x,ε) ≅ (a,b) ≅ ℝ.
-- But ball(x,ε) ⊆ E2 is 2-dimensional and (a,b) ⊆ ℝ is 1-dimensional.
-- A homeomorphism ℝ² ⊇ U → V ⊆ ℝ... given the connectivity argument:
-- Pick any t₀ ∈ (a,b). (a,b) \ {t₀} = (a,t₀) ∪ (t₀,b) is disconnected.
-- ball(x,ε) \ {f⁻¹(t₀)} should be connected.
-- f⁻¹(t₀) is some point c ∈ ball(x,ε).
-- So I still need: ball(x,ε) \ {c} is connected.

-- Fine. Let me prove THAT specific fact.
-- ball(x,ε) \ {c} is OPEN in E2 (ball is open, {c} is closed, so diff is open).
-- It suffices to show it's path-connected.
-- No wait, ball \ {c} is path-connected follows from:
-- {c}ᶜ is path-connected (by isPathConnected_compl_singleton_of_one_lt_rank)
-- and ball(x,ε) \ {c} = ball(x,ε) ∩ {c}ᶜ.
-- But intersection of path-connected and open convex isn't necessarily path-connected.

-- HOWEVER: ball(x,ε) \ {c} is open and connected in a locally path-connected space
-- (E2 is locally path-connected). So connected + locally path-connected + open → path-connected.
-- So I just need ball(x,ε) \ {c} to be CONNECTED.

-- A cleaner approach: ball(x,ε) is connected (convex).
-- ball(x,ε) \ {c}: removing an interior point from a connected open set in ℝⁿ, n ≥ 2.
-- Is there a Mathlib lemma for this?

-- FOUND IT! Use `Set.Countable.isPathConnected_compl_of_one_lt_rank`:
-- {c}ᶜ is path-connected.
-- So for any p, q ∈ {c}ᶜ, there's a path from p to q in {c}ᶜ.
-- BUT the path might leave ball(x,ε).

-- Hmm. I don't see a direct way.

-- WORKAROUND: Instead of showing ball \ {c} is connected,
-- show that the homeomorphism from ball(x,ε) to (a,b)
-- implies a homeomorphism from ball(x,ε) to ℝ.
-- But Brouwer says closedBall has FPT. The closure of ball(x,ε)
-- is closedBall(x,ε). If ball(x,ε) ≅ ℝ via h, does closedBall(x,ε) ≅ [-∞,∞]?
-- No, this doesn't work.

-- COMPLETELY DIFFERENT APPROACH:
-- C is compact. C ≅ S¹. S¹ is compact without isolated points.
-- If C has nonempty interior, then C contains a nonempty open set U.
-- U ⊆ C is open in E2. The preimage f⁻¹(U) is open in S¹.
-- If f⁻¹(U) = S¹, then C = f(S¹) = f(f⁻¹(U)) ⊆ closure U ⊆ closure(ball)
-- and also U ⊆ C ⊆ closure U, so C = closure U.
-- But C ≅ S¹ is a manifold without boundary, while closure of an open set
-- in ℝ² has boundary... this doesn't help formally.

-- FINAL APPROACH I'll implement:
-- Use Case Split:
-- Case 1: Image covers all of S¹ → closedBall ≅ S¹ → FPT contradiction
-- Case 2: Image misses a point of S¹ → embed into ℝ → connectivity contradiction
--   For connectivity: use that in ℝ² open ball minus point is path-connected.
--   Prove this using IsPathConnected.subset combined with sphere connectivity.

-- For ball(x,ε) \ {c} path-connected:
-- sphere(x, ‖c-x‖ + δ) for small δ > 0 is a connected subset of ball \ {c}
-- (sphere doesn't contain c since radius ≠ ‖c-x‖).
-- Wait, sphere(x, ‖c-x‖ + δ) has radius > ‖c-x‖ and c is at distance ‖c-x‖ from x,
-- so c is NOT on this sphere. And if ‖c-x‖ + δ < ε, sphere is inside ball. ✓
-- But we also need every point of ball \ {c} to connect to this sphere.
-- For a point p ∈ ball \ {c}: the segment from p toward the sphere...
-- this is still complicated.

-- OK SIMPLEST: I'll prove isPreconnected (ball x ε \ {c}) using
-- isPreconnected_of_forall_pair with explicit path construction.
-- Given p, q ∈ ball(x,ε) \ {c}:
-- There exist u, v with p, u, q, v all in ball(x,ε) \ {c} and
-- [p, u] ∪ [u, q] ⊆ ball(x,ε) \ {c}.
-- Choose u NOT on line(p, c) and NOT on line(q, c).
-- Then [p, u] avoids c and [u, q] avoids c.
-- Also [p, u] ⊆ ball and [u, q] ⊆ ball (convexity).

-- We need a point u ∈ ball(x,ε) that is not on line(c,p) and not on line(c,q).
-- In dim ≥ 2, the union of two lines through c has empty interior,
-- so ball(x,ε) is not covered by two lines.

-- This is provable but involves a LOT of linear algebra in Lean.
-- I think the most practical approach is to use a different angle entirely.

-- *** ULTIMATE SIMPLEST APPROACH ***
-- Don't prove ball minus point is connected.
-- Instead: Use that ball(x,ε) ⊆ C ≅ S¹ ⊆ ℝ² (as Metric.sphere 0 1 in ℝ×ℝ).
-- S¹ = Metric.sphere (0:ℝ×ℝ) 1.
-- Metric.sphere 0 1 ⊆ ℝ×ℝ is nowhere dense:
-- interior(Metric.sphere 0 1) = ∅ in ℝ×ℝ.
-- This is because sphere is the boundary of ball, and interior of boundary is empty
-- in a normed space.

-- AH WAIT. C ≅ S¹ ⊆ ℝ×ℝ, but C ⊆ E2 ≅ ℝ×ℝ.
-- The STANDARD S¹ = {(x,y) : x²+y²=1} has empty interior in ℝ².
-- C is HOMEOMORPHIC to S¹ but could be embedded very differently.
-- A priori, a homeomorphic copy of S¹ in ℝ² could have nonempty interior.
-- (Think of a space-filling curve... but that's not injective.)

-- For INJECTIVE maps, the image is homeomorphic to the domain.
-- So C ≅ S¹, and S¹ has certain topological properties.
-- The question is: does any homeomorphic copy of S¹ in ℝ² have empty interior?

-- This is TRUE (it's essentially what we're trying to prove), but it's a nontrivial
-- topological fact.

-- THE KEY INSIGHT I keep coming back to:
-- If C has nonempty interior, C contains ball(x,ε). Since C ≅ S¹,
-- ball(x,ε) embeds into S¹. But S¹ has the Brouwer fixed point property?
-- No, S¹ does NOT have the FPP (rotation). So this might work!

-- Specifically:
-- ball(x,ε) ⊆ C. closedBall(x,ε/2) ⊆ C (compact subset).
-- g : C → S¹ (homeomorphism). g(closedBall(x,ε/2)) = K ⊆ S¹ (compact).
-- g|closedBall : closedBall(x,ε/2) →≃ₜ K.
-- closedBall(x,ε/2) has the FPP (Brouwer). So K has the FPP.
-- If K = S¹: S¹ has FPP, contradicting antipodal map. ✓
-- If K ⊊ S¹: K ≅ [a,b] (connected compact in ℝ). [a,b] has FPP (IVT). Consistent. ✗

-- So the FPP only handles the K = S¹ case. For K ⊊ S¹, I need a different argument.

-- For K ⊊ S¹: K is a proper compact connected subset of S¹. So K is an arc.
-- K ⊆ S¹ \ {p} ≅ ℝ for some p ∈ S¹ \ K.
-- K corresponds to a compact connected subset of ℝ, i.e., a closed interval [a,b].
-- g : closedBall(x,ε/2) → [a,b] is a homeomorphism.
-- g(ball(x,ε/2)) is open in [a,b], connected, so = (c,d) ⊆ (a,b).
-- Pick t₀ ∈ (c,d). Let c₀ = g⁻¹(t₀) ∈ ball(x,ε/2).
-- (c,d) \ {t₀} = (c,t₀) ∪ (t₀,d) — disconnected.
-- g⁻¹((c,d) \ {t₀}) = ball(x,ε/2) \ {c₀} — should be connected.
-- Need: ball(x,ε/2) \ {c₀} is connected.

-- UGH, same sub-problem. Let me just PROVE IT.

-- Here is my plan: I'll prove ball_diff_singleton_isPreconnected
-- using isPathConnected_compl_singleton_of_one_lt_rank combined with
-- the fact that for any two points in ball \ {c}, the "broken line"
-- path through a carefully chosen third point stays in ball \ {c}.

-- Actually, wait. I just thought of something.
-- `isPathConnected_compl_singleton_of_one_lt_rank` gives that {c}ᶜ is path-connected.
-- For p, q ∈ ball(x,ε) \ {c}, there is a path γ : [0,1] → {c}ᶜ with γ(0)=p, γ(1)=q.
-- This path might leave ball(x,ε).
-- But ball(x,ε) is convex, so we can "project" the path into ball.
-- If we use the nearest-point projection to closedBall, it maps {c}ᶜ →... hmm,
-- the projection might map to c.

-- NEW IDEA: Use the straight line segment.
-- For p, q ∈ ball(x,ε) \ {c}, the segment [p,q] stays in ball (convex).
-- If c ∉ [p,q], we're done.
-- If c ∈ [p,q], perturb: since dim ≥ 2, there exists v with ‖v‖ = δ
-- perpendicular to (q-p) such that (p+q)/2 + v ∈ ball(x,ε).
-- Then [p, (p+q)/2+v] and [(p+q)/2+v, q] both avoid c
-- (since c is on line(p,q) but (p+q)/2+v is not).

-- This is provable! The perpendicular direction exists since dim ≥ 2.
-- The midpoint + v is in ball for small enough δ.
-- c is not on [p, mid+v] since c is on line(p,q) but mid+v is off it
-- (well, need to verify c is not on the new segments).

-- Actually if c = (1-t)p + tq for t ∈ (0,1), and m = (p+q)/2 + v with v ⊥ (q-p),
-- then the segment [p, m] parameterized as (1-s)p + s*m = p + s*(m-p) = p + s*((q-p)/2 + v).
-- For c to be on this segment: c = p + s*((q-p)/2 + v) for some s ∈ [0,1].
-- But c = p + t*(q-p). So t*(q-p) = s*((q-p)/2 + v).
-- Projecting onto q-p: t*‖q-p‖² = s*‖q-p‖²/2, so s = 2t.
-- Projecting onto v: 0 = s*‖v‖², so s = 0, hence t = 0, contradiction (t ∈ (0,1)).
-- So c is NOT on [p, m]. ✓ Similarly, c is not on [m, q]. ✓

-- GREAT! So the proof is:
-- Given p, q ∈ ball(x,ε)\{c}:
-- If c ∉ segment ℝ p q: path is [p,q] ⊆ ball (convex), avoids c. ✓
-- If c ∈ segment ℝ p q: let v ⊥ (q-p) with ‖v‖ small enough.
--   Let m = (p+q)/2 + v. m ∈ ball(x,ε) for small v. m ≠ c.
--   [p,m] avoids c (shown above). [m,q] avoids c (similar). Both in ball. ✓

-- Now I need to formalize finding v ⊥ (q-p) in E2.
-- E2 = EuclideanSpace ℝ (Fin 2). dim = 2.
-- For any nonzero w ∈ E2, there exists v ⊥ w with v ≠ 0 (since dim ≥ 2).

-- This is getting very long. Let me just write the actual Lean proof.
-- I'll structure it as helper lemmas + the main scc_empty_interior proof.

end
