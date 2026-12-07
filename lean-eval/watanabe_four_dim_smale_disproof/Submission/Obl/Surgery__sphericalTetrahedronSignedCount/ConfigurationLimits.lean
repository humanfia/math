import Submission.Obl.Surgery__sphericalTetrahedronSignedCount.BoundaryTargets
import Submission.Obl.Configuration__existsClutchingPropagator.LocalAngular

/-!
# Limits on the finite collision faces

We keep all vertices labelled, and allow the four vertices to collide at
unrelated rates. Compactness of the ordinary unit directions gives a limit
for each edge along an ultrafilter.
-/

namespace Submission.Obl.Surgery__sphericalTetrahedronSignedCount

open Submission.Lib.TetrahedronDegree Submission.Lib.TetrahedronIntegral
open Submission.Lib.TetrahedronGraphs
open Submission.Obl.Configuration__existsClutchingPropagator
open Set Filter NormedSpace Topology Metric

noncomputable section

variable {p : SmoothLoop}

/-- The tuple of the six evaluations in the separate base and point coordinates. -/
def directions (G : DirectionMap p) (q : Base) (x : Fin 4 → E) (e : Fin 6) : E :=
  onPair G.toFun (q, x (firstVertex e), x (lastVertex e))

theorem directions_eq_edgeMap (G : DirectionMap p) (z : Total) (e : Fin 6) :
    directions G (parameter z) (vertex z) e = edgeMap G e z := rfl

theorem vertices_ne (e : Fin 6) : firstVertex e ≠ lastVertex e := by decide +revert

/-- The index of a pair in the six target factors, independent of its orientation. -/
def edgeIndex (i j : Fin 4) (h : i ≠ j) : Fin 6 :=
  ordering.symm ⟨s(i,j), fun hd ↦ h (Sym2.mk_isDiag_iff.mp hd)⟩

theorem edgeIndex_ne {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    edgeIndex i k hik ≠ edgeIndex j k hjk := by
  intro h
  exact hij (Sym2.congr_left.mp (congrArg Subtype.val (ordering.symm.injective h)))

theorem directions_edgeIndex (G : DirectionMap p) {q : Base} (hq : q ∈ square)
    {x : Fin 4 → E} (hx : Function.Injective x) (i j : Fin 4) (hij : i ≠ j) :
    directions G q x (edgeIndex i j hij) = onPair G.toFun (q, x i, x j) := by
  let e := edgeIndex i j hij
  have h (e : Fin 6) : s(firstVertex e, lastVertex e) = (ordering e).val := by
    fin_cases e <;> rfl
  have he : s(firstVertex e, lastVertex e) = s(i,j) :=
    (h e).trans (congrArg Subtype.val (ordering.apply_symm_apply _))
  change onPair _ (q, x (firstVertex e), x (lastVertex e)) = _
  rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂]
  exact G.symmetric (q, x i, x j) hq (hx.ne hij)

theorem continuousAt_onPair (G : DirectionMap p) {q : Base} (hq : q ∈ square)
    {x y : E} (hxy : x ≠ y) : ContinuousAt (onPair G.toFun) (q,x,y) := by
  have hs := G.smooth (pairPolar (q,x,y)) hq (norm_nonneg _)
    (norm_normalize (sub_ne_zero.mpr hxy.symm))
  exact hs.continuousAt.comp (smoothAt_pairPolar (z := (q,x,y)) hxy).continuousAt

variable {A : Type*} {l : Filter A} [NeBot l]
  {q : A → Base} {x : A → Fin 4 → E} {q₀ : Base} {v : Fin 4 → E} {y : Fin 6 → E}

omit [NeBot l] in
theorem limit_between (G : DirectionMap p)
    (hcfg : ∀ᶠ a in l, q a ∈ square ∧ Function.Injective (x a))
    (hy : Tendsto (fun a ↦ directions G (q a) (x a)) l (𝓝 y))
    (i j : Fin 4) (h : i ≠ j) :
    Tendsto (fun a ↦ onPair G.toFun (q a, x a i, x a j)) l (𝓝 (y (edgeIndex i j h))) := by
  apply (tendsto_pi_nhds.mp hy (edgeIndex i j h)).congr'
  filter_upwards [hcfg] with a ha
  exact directions_edgeIndex G ha.1 ha.2 i j h

/-- In a proper finite collision, the edges from the colliding vertices to
any distinct limiting vertex have the same output. -/
theorem collision_repeats_edge (G : DirectionMap p)
    (hcfg : ∀ᶠ a in l, q a ∈ square ∧ Function.Injective (x a))
    (hq : Tendsto q l (𝓝 q₀)) (hs : q₀ ∈ square)
    (hv : ∀ i, Tendsto (fun a ↦ x a i) l (𝓝 (v i)))
    (hy : Tendsto (fun a ↦ directions G (q a) (x a)) l (𝓝 y))
    {i j k : Fin 4} (hij : i ≠ j) (hsame : v i = v j) (hout : v i ≠ v k) :
    ¬Function.Injective y := by
  have hik : i ≠ k := fun h ↦ hout (congrArg _ h)
  have hjk : j ≠ k := fun h ↦ hout (hsame.trans (congrArg _ h))
  have hlim (m : Fin 4) (hm : m ≠ k) (hne : v m ≠ v k) :
      y (edgeIndex m k hm) = onPair G.toFun (q₀,v m,v k) :=
    tendsto_nhds_unique (limit_between G hcfg hy m k hm)
      ((continuousAt_onPair G hs hne).tendsto.comp (hq.prodMk_nhds ((hv m).prodMk_nhds (hv k))))
  intro h
  apply edgeIndex_ne hij hik hjk (h ?_)
  rw [hlim i hik hout, hlim j hjk (hsame ▸ hout), hsame]

/-- A map into a compact set converges along every ultrafilter eventually
carried by that set. -/
theorem compact_limit {B : Type*} [TopologicalSpace B] (U : Ultrafilter A)
    (f : A → B) {K : Set B} (hK : IsCompact K) (hf : ∀ᶠ a in U, f a ∈ K) :
    ∃ b ∈ K, Tendsto f (U : Filter A) (𝓝 b) :=
  hK.ultrafilter_le_nhds' (U.map f) hf

theorem unit_limit (U : Ultrafilter A) (f : A → E) (hf : ∀ᶠ a in U, f a ≠ 0) :
    ∃ u : E, ‖u‖ = 1 ∧ Tendsto (fun a ↦ normalize (f a)) (U : Filter A) (𝓝 u) := by
  have h := compact_limit U (fun a ↦ normalize (f a)) (isCompact_sphere (0 : E) 1)
    (hf.mono fun a ha ↦ mem_sphere_zero_iff_norm.mpr (norm_normalize ha))
  simpa only [mem_sphere_zero_iff_norm] using h

/-- At a total collision, apply the frame at the common limit to the
entire four-point configuration. Its ordinary powered directions converge
edge by edge to the prescribed collision values. -/
theorem totalCollision_mem_triangleLocus (G : DirectionMap p) (U : Ultrafilter A)
    (hcfg : ∀ᶠ a in U, q a ∈ square ∧ Function.Injective (x a))
    (hq : Tendsto q (U : Filter A) (𝓝 q₀)) (hs : q₀ ∈ square) {c : E}
    (hv : ∀ i, Tendsto (fun a ↦ x a i) (U : Filter A) (𝓝 c))
    (hy : Tendsto (fun a ↦ directions G (q a) (x a)) (U : Filter A) (𝓝 y)) :
    y ∈ triangleLocus := by
  let L := p.frame (q₀,c)
  suffices hc : Tendsto (fun a ↦ chordTuple G.degree (fun i ↦ L (x a i))) (U : Filter A) (𝓝 y) by
    exact isClosed_triangleLocus.mem_of_tendsto hc (.of_forall fun a ↦ chordTuple_mem_triangleLocus _ _)
  apply tendsto_pi_nhds.mpr
  intro e
  let i := firstVertex e
  let j := lastVertex e
  let w (a : A) := x a j - x a i
  have hw : ∀ᶠ a in U, w a ≠ 0 :=
    hcfg.mono fun a ha ↦ sub_ne_zero.mpr (ha.2.ne (vertices_ne e).symm)
  obtain ⟨u,hu,hdir⟩ := unit_limit U w hw
  have h0 : Tendsto (fun a ↦ ‖w a‖) (U : Filter A) (𝓝 0) := by
    simpa [w] using ((hv j).sub (hv i)).norm
  have hpolar := hq.prodMk_nhds ((hv i).prodMk_nhds (h0.prodMk_nhds hdir))
  have hG := (G.smooth (q₀,c,0,u) hs le_rfl hu).continuousAt.tendsto.comp hpolar
  have he := tendsto_nhds_unique (tendsto_pi_nhds.mp hy e) hG
  rw [G.collision q₀ hs c u hu] at he
  have hLu : L u ≠ 0 := by
    intro h
    have hu' := frame_injective p hs c (h.trans L.map_zero.symm)
    simp [hu'] at hu
  rw [he]
  have ht := (continuousAt_poweredDirection G.degree hLu).tendsto.comp
    (L.continuous.continuousAt.tendsto.comp hdir)
  apply ht.congr'
  filter_upwards [hw] with a ha
  change poweredDirection _ (L (normalize (w a))) =
    poweredDirection _ (L (x a j) - L (x a i))
  rw [← map_sub, NormedSpace.normalize, map_smul, poweredDirection_smul _ (inv_pos.mpr (norm_pos_iff.mpr ha))]

end

end Submission.Obl.Surgery__sphericalTetrahedronSignedCount
