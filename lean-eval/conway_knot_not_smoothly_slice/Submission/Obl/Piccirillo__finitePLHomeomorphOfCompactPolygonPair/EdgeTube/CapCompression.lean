-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/CapCompression.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.LocalCovers
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.PlanePush
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.Subdivision

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology NNReal
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (HasAffineFormulasAt)
open Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm (homeomorph_of_displacement)

/-- A compact convex set fits by an ambient finite-affine contraction into
any germ at one of its points. All intermediate images stay in the set. -/
theorem compress_convex_preserving_coordinates {C U O : Set R3} (hc : IsCompact C) (cv : Convex ℝ C)
    (oU : IsOpen U) (sU : C ⊆ U) {p : R3} (cp : p ∈ C) (near : O ∈ 𝓝 p) :
    ∃ u : R3 ≃ₜ R3, AffineCharts u ∧ SupportedIn u U ∧ MapsTo u C (C ∩ O) ∧
      ∀ (i : Fin 3) (x : R3), x i = p i → u x i = p i := by
  obtain ⟨β,L,fβ,lβ,rβ,ck,sk,one⟩ := exists_PL_cutoff hc oU sU
  let shift (x : R3) := p-x
  have lc : LipschitzWith 1 shift := by
    apply LipschitzWith.mk_one
    intro x y
    change dist (p-x) (p-y) ≤ dist x y
    rw [dist_eq_norm,dist_eq_norm,show p-x-(p-y) = -(x-y) by abel,norm_neg]
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn
    (cubeCoordinates.continuous.comp lc.continuous).continuousOn
  let W := (max 0 M).toNNReal
  have wM : M ≤ (W:ℝ) := by simp [W]
  let width (x : R3) := (W:ℝ)*β x
  let E := clippedError width shift
  have fE : Formulas E := clippedError_formulas (fβ.smul (W:ℝ)) ((Formulas.const p).sub Formulas.id)
  obtain ⟨B,lE⟩ : ∃ B, LipschitzWith B E :=
    ⟨_,lipschitzOnWith_univ.mp (clippedError_lipschitz (scale_lipschitz lβ W) lc.lipschitzOnWith)⟩
  obtain ⟨t,ht,ht₁,htB⟩ := small_scale 1 B zero_lt_one
  have tlt : (t:ℝ) < 1 := by simpa using ht₁
  let q : ℝ := 1 - t
  have qp : 0 < q := sub_pos.mpr tlt
  have qlt : q < 1 := sub_lt_self _ ht
  have dl : LipschitzWith (1/2 : ℝ≥0) (fun x => (t:ℝ) • E x) := by
    apply LipschitzWith.weaken (K := t*B) _ htB
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ (t:ℝ) from t.2),NNReal.coe_mul,mul_assoc] using!
      mul_le_mul_of_nonneg_left (lE.dist_le_mul x y) (show 0 ≤ (t:ℝ) from t.2)
  obtain ⟨v,ev⟩ := homeomorph_of_displacement _ dl
  have fv : Formulas v := by
    rw [funext ev]
    exact Formulas.id.add (fE.smul (t:ℝ))
  have onC (x : R3) (hx : x ∈ C) : v x = x + (t:ℝ) • (p-x) := by
    rw [ev]
    apply congrArg (fun z : R3 => x + (t:ℝ) • z)
    apply clippedError_eq
    simpa [width,(one x hx).eq_of_nhds] using (hM x hx).trans wM
  have maps : MapsTo v C C := fun x hx => (onC x hx).symm ▸
    cv.add_smul_sub_mem hx cp ⟨t.2,tlt.le⟩
  have distance (x : R3) (hx : x ∈ C) : dist (v x) p = q * dist x p := by
    rw [onC x hx,dist_eq_norm,dist_eq_norm,
      show x + (t:ℝ) • (p-x) - p = q • (x-p) by dsimp [q]; module,
      norm_smul,Real.norm_eq_abs,abs_of_pos qp]
  let K := tsupport β
  have vf : EqOn v id Kᶜ := by
    intro x hx
    rw [ev,show E x = 0 from clippedError_zero shift (by
      simp [width,image_eq_zero_of_notMem_tsupport hx]),smul_zero,add_zero,id_eq]
  have plane (i : Fin 3) (x : R3) (hx : x i = p i) : v x i = p i := by
    have nw : 0 ≤ width x := mul_nonneg W.coe_nonneg (rβ x).1
    have ex : E x i = 0 := by
      change max (-width x) (min (width x) (p i - x i)) = 0
      rw [hx,sub_self,min_eq_right nw,max_eq_right (neg_nonpos.mpr nw)]
    rw [ev]
    change x i + (t:ℝ) * E x i = p i
    simp [ex,hx]
  have iter (n : ℕ) : Formulas (v^n) ∧ EqOn (v^n : R3 ≃ₜ R3) id Kᶜ ∧
      ∀ x ∈ C, (v^n) x ∈ C ∧ dist ((v^n) x) p = q^n * dist x p := by
    induction n with
    | zero => exact ⟨Formulas.id,fun _ _ => rfl,fun x hx => ⟨hx,by simp⟩⟩
    | succ n ih =>
      rw [pow_succ']
      refine ⟨fv.comp ih.1,fun x hx => ?_,fun x hx => ?_⟩
      · change v ((v^n) x) = x
        rw [ih.2.1 hx,id_eq,vf hx,id_eq]
      · have last := ih.2.2 x hx
        change v ((v^n) x) ∈ C ∧ dist (v ((v^n) x)) p = _
        exact ⟨maps last.1,by rw [distance _ last.1,last.2,pow_succ']; ring⟩
  obtain ⟨d,hd,sd⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨R,hR,sR⟩ := hc.isBounded.subset_ball_lt 0 p
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hd hR) qlt
  refine ⟨v^n,charts_of_forward_selection _ (iter n).1,⟨K,ck,sk,(iter n).2.1⟩,fun x hx =>
    ⟨((iter n).2.2 x hx).1,sd ?_⟩,?_⟩
  · apply mem_ball.mpr
    rw [((iter n).2.2 x hx).2]
    exact (mul_le_mul_of_nonneg_left (mem_ball.mp (sR hx)).le (pow_nonneg qp.le n)).trans_lt
      ((lt_div_iff₀ hR).mp hn)
  · intro i x hx
    clear hn
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [pow_succ']
      exact plane i _ ih

theorem compress_convex_to_germ {C U O : Set R3} (hc : IsCompact C) (cv : Convex ℝ C)
    (oU : IsOpen U) (sU : C ⊆ U) {p : R3} (cp : p ∈ C) (near : O ∈ 𝓝 p) :
    ∃ u : R3 ≃ₜ R3, AffineCharts u ∧ SupportedIn u U ∧ MapsTo u C (C ∩ O) := by
  obtain ⟨u,cu,su,mu,_⟩ := compress_convex_preserving_coordinates hc cv oU sU cp near
  exact ⟨u,cu,su,mu⟩

/-- A finite affine germ of an ambient homeomorphism gives a finite affine
inverse germ on the image side. -/
theorem inverse_PLAt {h : R3 ≃ₜ R3} {x : R3} (pl : PLAt h x) : PLAt h.symm (h x) := by
  obtain ⟨F,hF⟩ := pl
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hF
  let P := closedBall x (r/2)
  have hp : closure (interior P) = P := by
    rw [show P = closedBall x (r/2) from rfl,interior_closedBall _ (half_pos hr).ne',
      closure_ball _ (half_pos hr).ne']
  let j := h.image P
  obtain ⟨G,hG⟩ := Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.inverse_formulas_of_closed_source
    j isClosed_closedBall hp F (fun y => sub (closedBall_subset_ball (half_lt_self hr) y.2))
  have nbd : h '' P ∈ 𝓝 (h x) := by
    rw [← h.preimage_symm]
    apply h.symm.continuous.continuousAt.preimage_mem_nhds
    rw [h.symm_apply_apply]
    exact closedBall_mem_nhds _ (half_pos hr)
  refine ⟨G,mem_of_superset nbd ?_⟩
  intro y hy
  exact hG ⟨y,hy⟩

/-- A compactly supported PL change stays globally finite-affine when
transported by a chart which has only local affine germs on its support
neighborhood. -/
theorem affine_conjugate_on_support (h u : R3 ≃ₜ R3) {U : Set R3} (move : SupportedIn u U)
    (charts : AffineCharts u) (reg : ∀ x ∈ U, PLAt h x) :
    AffineCharts (h.symm.trans (u.trans h)) := by
  classical
  obtain ⟨D,cD,sD,off⟩ := move
  let v := h.symm.trans (u.trans h)
  have inside {x : R3} (hx : x ∈ D) : u x ∈ D := by
    by_contra hn
    exact hn ((u.injective (off hn)).symm ▸ hx)
  have localP (y : R3) (hy : y ∈ h '' D) : PLAt v y := by
    obtain ⟨x,hx,rfl⟩ := hy
    have h1 := inverse_PLAt (reg x (sD hx))
    obtain ⟨F,hF⟩ := charts.forward
    have h2 : HasAffineFormulasAt u x :=
      ⟨F,Eventually.of_forall hF⟩
    have h3 : HasAffineFormulasAt h (u x) :=
      reg _ (sD (inside hx))
    have h4 := h3.comp h2 u.continuous.continuousAt
    have h5 : HasAffineFormulasAt
        (u.trans h) (h.symm (h x)) := by rw [h.symm_apply_apply]; exact h4
    exact h5.comp h1 h.symm.continuous.continuousAt
  obtain ⟨w,_,_,G,hG⟩ := formulas_on_thickening (cD.image h.continuous) localP one_pos
  apply charts_of_forward_selection
  refine ⟨insert (AffineMap.id ℝ R3) G,fun y => ?_⟩
  by_cases hy : y ∈ h '' D
  · obtain ⟨L,hL,eq⟩ := hG _ (self_subset_cthickening _ hy)
    exact ⟨L,Finset.mem_insert_of_mem hL,eq⟩
  · have hd : h.symm y ∉ D := fun hh => hy ⟨_,hh,h.apply_symm_apply _⟩
    exact ⟨_,Finset.mem_insert_self ..,by change h (u (h.symm y)) = y; rw [off hd,id_eq,h.apply_symm_apply]⟩

/-- A global finite-affine model matching a point germ can be expanded onto
any compact convex cap within the PL region. -/
theorem extend_model_on_cap (h model : R3 ≃ₜ R3) (cm : AffineCharts model)
    {C U : Set R3} (hc : IsCompact C) (cv : Convex ℝ C) (oU : IsOpen U) (sU : C ⊆ U)
    {p : R3} (cp : p ∈ C) (eqp : ⇑model =ᶠ[𝓝 p] h) (reg : ∀ x ∈ U, PLAt h x) :
    ∃ g : R3 ≃ₜ R3, AffineCharts g ∧ EqOn g h C ∧
      ∀ x, x ∉ U → model x ∉ h '' U → g x = model x := by
  obtain ⟨u,cu,su,inc⟩ := compress_convex_to_germ hc cv oU sU cp eqp
  let v := h.symm.trans (u.trans h)
  have fv : AffineCharts v := affine_conjugate_on_support h u su cu reg
  let g := u.trans (model.trans v.symm)
  have act (x : R3) : v (h x) = h (u x) := by simp [v]
  refine ⟨g,cu.trans (cm.trans fv.symm),fun x hx => ?_,fun x nx ny => ?_⟩
  · apply v.injective
    change v (v.symm (model (u x))) = v (h x)
    rw [v.apply_symm_apply,act]
    exact (inc hx).2
  · change v.symm (model (u x)) = model x
    rw [su.eq_off nx,v.symm_apply_eq]
    have nf : h.symm (model x) ∉ U := fun hi => ny ⟨_,hi,h.apply_symm_apply _⟩
    simp [v,su.eq_off nf]

/-- Simultaneous extension over two disjoint cap neighborhoods. A single
global finite-affine model of the two point germs gives a single global
finite-affine model of the two complete compact caps. -/
theorem extend_model_on_two_caps (h model : R3 ≃ₜ R3) (cm : AffineCharts model)
    {C₁ C₂ U₁ U₂ : Set R3} (c₁ : IsCompact C₁) (c₂ : IsCompact C₂)
    (v₁ : Convex ℝ C₁) (v₂ : Convex ℝ C₂) (o₁ : IsOpen U₁) (o₂ : IsOpen U₂)
    (s₁ : C₁ ⊆ U₁) (s₂ : C₂ ⊆ U₂) (disj : Disjoint U₁ U₂)
    {p q : R3} (pc : p ∈ C₁) (qc : q ∈ C₂)
    (gp : ⇑model =ᶠ[𝓝 p] h) (gq : ⇑model =ᶠ[𝓝 q] h) (reg : ∀ x ∈ U₁ ∪ U₂, PLAt h x) :
    ∃ g : R3 ≃ₜ R3, AffineCharts g ∧ EqOn g h (C₁ ∪ C₂) := by
  obtain ⟨f,cf,eq₁,out₁⟩ := extend_model_on_cap h model cm c₁ v₁ o₁ s₁ pc gp
    (fun x hx => reg _ (Or.inl hx))
  have newq : ⇑f =ᶠ[𝓝 q] h := by
    filter_upwards [gq,o₂.mem_nhds (s₂ qc)] with x he hx
    have nx := Set.disjoint_right.mp disj hx
    exact (out₁ x nx (he ▸ fun hi => nx (h.injective.mem_set_image.mp hi))).trans he
  obtain ⟨g,cg,eq₂,out₂⟩ := extend_model_on_cap h f cf c₂ v₂ o₂ s₂ qc newq
    (fun x hx => reg _ (Or.inr hx))
  refine ⟨g,cg,EqOn.union ?_ eq₂⟩
  intro x hx
  have nx := Set.disjoint_left.mp disj (s₁ hx)
  exact (out₂ x nx ((eq₁ hx) ▸ fun hi => nx (h.injective.mem_set_image.mp hi))).trans (eq₁ hx)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
