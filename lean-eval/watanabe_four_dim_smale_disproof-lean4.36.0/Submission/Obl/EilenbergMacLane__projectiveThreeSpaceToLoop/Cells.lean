import Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop.Extension
import Submission.Obl.ProjectiveSpace__threeSpaceIntegralHomology.Computation

namespace Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop
open Set Topology Metric
open Submission.Lib.FixedDisk (V)
open scoped LinearAlgebra.Projectivization unitInterval

noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem projective_t2 (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] : T2Space (ℙ ℂ W) := by
  rw [t2Space_iff_of_isOpenQuotientMap Projectivization.isOpenQuotientMap_mk',
    ← isOpen_compl_iff]
  let v (p : {w : W // w ≠ 0} × {w : W // w ≠ 0}) : Fin 2 → W := ![p.2.val,p.1.val]
  have hv : Continuous v := continuous_pi fun i ↦ by fin_cases i <;> dsimp [v] <;> fun_prop
  convert (isOpen_setOfPred_linearIndependent (𝕜 := ℂ) (ι := Fin 2) (E := W)).preimage hv using 1
  ext p
  change (¬ Projectivization.mk ℂ p.1.val _ = Projectivization.mk ℂ p.2.val _) ↔
    LinearIndependent ℂ ![p.2.val,p.1.val]
  rw [LinearIndependent.pair_iff' p.2.2, Projectivization.mk_eq_mk_iff']
  simp

def hyperplane : C(ℙ ℂ E, ℙ ℂ (ℂ × E)) :=
  ⟨Projectivization.map (LinearMap.inr ℂ ℂ E) LinearMap.inr_injective,
    Projectivization.continuous_map _ (continuous_const.prodMk continuous_id)⟩

variable {m : ℕ} (T : V m ≃L[ℝ] E)

private def cellVector (w : Disk m) : ℂ × E := (((1 - ‖w.val‖ : ℝ) : ℂ), T w.val)

private theorem cellVector_ne (w : Disk m) : cellVector T w ≠ 0 := by
  intro h
  have h' : w.val = 0 := T.map_eq_zero_iff.mp (congrArg Prod.snd h)
  have hf := congrArg Prod.fst h
  simp [cellVector, h'] at hf

/-- A disk characteristic map for the complement of a complex hyperplane. -/
def cell : C(Disk m, ℙ ℂ (ℂ × E)) :=
  ⟨fun w ↦ Projectivization.mk ℂ (cellVector T w) (cellVector_ne T w),
    Projectivization.continuous_mk (f := cellVector T) (by unfold cellVector; fun_prop) _⟩

private theorem rim_ne (w : Rim m) : T w.val ≠ 0 := by
  intro h
  have hw := mem_sphere_zero_iff_norm.mp w.2
  simp [T.map_eq_zero_iff.mp h] at hw

private def attach : C(Rim m, ℙ ℂ E) :=
  ⟨fun w ↦ Projectivization.mk ℂ (T w.val) (rim_ne T w),
    Projectivization.continuous_mk (T.continuous.comp continuous_subtype_val) _⟩

private theorem cell_rim (w : Rim m) : cell T (rimPoint w) = hyperplane (attach T w) := by
  change Projectivization.mk ℂ _ _ = Projectivization.map (LinearMap.inr ℂ ℂ E) LinearMap.inr_injective (Projectivization.mk ℂ (T w.val) (rim_ne T w))
  rw [Projectivization.map_mk]
  congr 1
  exact Prod.ext (by simp [cellVector,rimPoint,mem_sphere_zero_iff_norm.mp w.2]) rfl

private theorem cell_surjective : Function.Surjective (cell T) := by
  have positiveFirst (s : ℝ) (hs : 0 ≤ s) (v : E) (hsv : ((s : ℂ),v) ≠ 0) :
      ∃ w, cell T w = Projectivization.mk ℂ ((s : ℂ),v) hsv := by
    let z := T.symm v
    let r := s + ‖z‖
    have hr : 0 < r := by
      change 0 < s + ‖z‖
      by_cases hv : v = 0
      · subst v
        have : s ≠ 0 := fun h ↦ hsv (by simp [h])
        positivity
      · exact add_pos_of_nonneg_of_pos hs (norm_pos_iff.mpr (T.symm.map_ne_zero_iff.mpr hv))
    have hn : ‖r⁻¹ • z‖ = r⁻¹ * ‖z‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    have hmul : r⁻¹ * s + r⁻¹ * ‖z‖ = 1 := by rw [← mul_add]; exact inv_mul_cancel₀ hr.ne'
    let w : Disk m := ⟨r⁻¹ • z,mem_closedBall_zero_iff.mpr (hn ▸ by nlinarith [inv_pos.mpr hr])⟩
    refine ⟨w,(Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨((r⁻¹ : ℝ) : ℂ),?_⟩⟩
    apply Prod.ext
    · change ((r⁻¹ : ℝ) : ℂ) * s = ↑(1 - ‖r⁻¹ • z‖)
      rw [hn, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (by linarith)
    · change ((r⁻¹ : ℝ) : ℂ) • v = T (r⁻¹ • z)
      rw [map_smul, T.apply_symm_apply]
      exact Complex.coe_smul .. 
  apply Projectivization.ind
  rintro ⟨s,v⟩ hsv
  by_cases hs : s = 0
  · subst s
    exact positiveFirst 0 le_rfl v (by simpa using hsv)
  · have hne : ((1 : ℂ),s⁻¹ • v) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst h)
    obtain ⟨w,hw⟩ := positiveFirst 1 zero_le_one (s⁻¹ • v) (by simp)
    refine ⟨w,hw.trans ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨s⁻¹,?_⟩)⟩
    exact Prod.ext (by simp [hs]) rfl

private theorem cell_eq {u v : Disk m} (h : cell T u = cell T v) :
    u = v ∨ ‖u.val‖ = 1 ∧ ‖v.val‖ = 1 := by
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  let a := 1 - ‖u.val‖
  let b := 1 - ‖v.val‖
  have ha : 0 ≤ a := sub_nonneg.mpr (mem_closedBall_zero_iff.mp u.2)
  have hb : 0 ≤ b := sub_nonneg.mpr (mem_closedBall_zero_iff.mp v.2)
  have h₁ : c * (b : ℂ) = (a : ℂ) := congrArg Prod.fst hc
  have h₂ : c • T v.val = T u.val := congrArg Prod.snd hc
  by_cases hz : b = 0
  · rw [hz, Complex.ofReal_zero, mul_zero] at h₁
    have : a = 0 := Complex.ofReal_eq_zero.mp h₁.symm
    exact Or.inr ⟨by dsimp [a] at this; linarith, by dsimp [b] at hz; linarith⟩
  · let k := a / b
    have hk : c = (k : ℂ) := by
      dsimp [k]
      rw [Complex.ofReal_div]
      exact (eq_div_iff (Complex.ofReal_ne_zero.mpr hz)).mpr h₁
    have huv : k • v.val = u.val := T.injective (by
      rw [map_smul, ← Complex.coe_smul]
      exact hk ▸ h₂)
    have hn := congrArg norm huv
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg ha hb)] at hn
    have hkb : k * b = a := div_mul_cancel₀ a hz
    have h1 : k = 1 := by dsimp [a,b] at hkb; nlinarith
    exact Or.inl (Subtype.ext (by simpa only [h1,one_smul] using huv.symm))

variable [FiniteDimensional ℂ E]

private theorem quotient_cell : IsQuotientMap (cell T) :=
  have := projective_t2 (ℂ × E)
  .of_surjective_continuous (cell_surjective T) (cell T).continuous

variable {X : Type} [TopologicalSpace X]

/-- A map on a projective hyperplane extends over the adjacent cell if its
attaching map extends over the disk. -/
theorem extend_projective {n : ℕ} (T : V (n+1) ≃L[ℝ] E) (x : X) [PathConnectedSpace X]
    [Subsingleton (π_ n X x)] (f : C(ℙ ℂ E,X)) :
    ∃ F : C(ℙ ℂ (ℂ × E),X), ∀ z, F (hyperplane z) = f z := by
  obtain ⟨g,hg⟩ := disk_extension x (f.comp (attach T))
  have fac : Function.FactorsThrough g (cell T) := by
    intro u v h
    rcases cell_eq T h with rfl | ⟨hu,hv⟩
    · rfl
    let p : Rim _ := ⟨u.val,mem_sphere_zero_iff_norm.mpr hu⟩
    let q : Rim _ := ⟨v.val,mem_sphere_zero_iff_norm.mpr hv⟩
    have hi := (cell_rim T p).symm.trans (h.trans (cell_rim T q))
    have hinj : Function.Injective (hyperplane (E := E)) := Projectivization.map_injective (f := LinearMap.inr ℂ ℂ E) LinearMap.inr_injective
    exact (hg p).trans ((congrArg f (hinj hi)).trans (hg q).symm)
  let F := (quotient_cell T).lift g fac
  refine ⟨F, fun z ↦ ?_⟩
  let u := T.symm z.rep
  have hu : u ≠ 0 := T.symm.map_ne_zero_iff.mpr z.rep_ne_zero
  let w : Rim _ := ⟨‖u‖⁻¹ • u,mem_sphere_zero_iff_norm.mpr (by simp [norm_smul,hu])⟩
  have hw : attach T w = z := by
    conv_rhs => rw [← z.mk_rep]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    refine ⟨((‖u‖⁻¹ : ℝ) : ℂ),?_⟩
    change _ = T (‖u‖⁻¹ • u)
    rw [map_smul, T.apply_symm_apply]
    exact Complex.coe_smul ..
  rw [← hw, ← cell_rim]
  exact (DFunLike.congr_fun ((quotient_cell T).lift_comp g fac) (rimPoint w)).trans (hg w)

open Submission.Lib.PrincipalDelooping (mapLoop)
open Submission.Obl.Disk__framingKernelFromSixthHomotopy (exists_cube_disk)

private def Realizes {x : X} (g : GenLoop (Fin 2) X x) (P : Type) [TopologicalSpace P] : Prop :=
  ∃ (v : C(P,X)) (b : P) (q : GenLoop (Fin 2) P b) (h : v b = x), mapLoop v h q = g

private theorem realizes_map {x : X} {g : GenLoop (Fin 2) X x} {P P' : Type}
    [TopologicalSpace P] [TopologicalSpace P'] (h : Realizes g P) (i : C(P,P'))
    (ext : ∀ v : C(P,X), ∃ w : C(P',X), ∀ p, w (i p) = v p) : Realizes g P' := by
  obtain ⟨v,b,q,hv,hq⟩ := h
  obtain ⟨w,hw⟩ := ext v
  exact ⟨w,i b,mapLoop i rfl q,(hw b).trans hv,
    (GenLoop.ext _ _ fun u ↦ hw (q u)).trans hq⟩

private theorem realizes_line {x : X} (g : GenLoop (Fin 2) X x) :
    Realizes g (ℙ ℂ (ℂ × ℂ)) := by
  let T : V 2 ≃L[ℝ] ℂ :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [V])).toContinuousLinearEquiv
  obtain ⟨d,hd⟩ := exists_cube_disk 2
  let a := g.val.comp (ContinuousMap.ofClass d.symm)
  have aRim (w : Disk 2) (h : ‖w.val‖ = 1) : a w = x :=
    g.property _ ((hd (d.symm w)).mpr ((congrArg (fun z : Disk 2 ↦ ‖z.val‖) (d.apply_symm_apply w)).trans h))
  have fac : Function.FactorsThrough a (cell T) := fun u v h ↦ by
    rcases cell_eq T h with rfl | ⟨hu,hv⟩
    · rfl
    · exact (aRim u hu).trans (aRim v hv).symm
  let v := (quotient_cell T).lift a fac
  let q := (cell T).comp (ContinuousMap.ofClass d)
  let b := q 0
  have h0 : (0 : Q 2) ∈ Bd 2 := ⟨0,Or.inl rfl⟩
  have hb (u) (hu : u ∈ Bd 2) : q u = b := by
    let p : Rim 2 := ⟨(d u).val,mem_sphere_zero_iff_norm.mpr ((hd _).mp hu)⟩
    let p₀ : Rim 2 := ⟨(d 0).val,mem_sphere_zero_iff_norm.mpr ((hd _).mp h0)⟩
    have he : attach T p = attach T p₀ :=
      (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
        ⟨T p.val / T p₀.val, div_mul_cancel₀ _ (rim_ne T p₀)⟩
    exact (cell_rim T p).trans ((congrArg hyperplane he).trans (cell_rim T p₀).symm)
  have hv (u) : v (q u) = g u := (DFunLike.congr_fun ((quotient_cell T).lift_comp a fac) (d u)).trans
    (congrArg g (d.symm_apply_apply u))
  exact ⟨v,b,⟨q,hb⟩,(hv 0).trans (g.2 _ h0),GenLoop.ext _ _ hv⟩

/-- A representative of a degree-two class extends over projective three-space
when the third and fifth homotopy groups of the target vanish. -/
theorem realizes_projective {x : X} [PathConnectedSpace X]
    [Subsingleton (π_ 3 X x)] [Subsingleton (π_ 5 X x)] (g : GenLoop (Fin 2) X x) :
    ∃ (v : C(ℙ ℂ (EuclideanSpace ℂ (Fin 4)),X)) (b : ℙ ℂ (EuclideanSpace ℂ (Fin 4))) (q : GenLoop (Fin 2) _ b)
      (h : v b = x), mapLoop v h q = g := by
  let T₂ : V 4 ≃L[ℝ] (ℂ × ℂ) :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [V,Module.finrank_prod])).toContinuousLinearEquiv
  let T₃ : V 6 ≃L[ℝ] (ℂ × ℂ × ℂ) :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [V,Module.finrank_prod])).toContinuousLinearEquiv
  have h₂ := realizes_map (realizes_line g) hyperplane (extend_projective (n := 3) T₂ x)
  have h₃ := realizes_map h₂ hyperplane (extend_projective (n := 5) T₃ x)
  let L : (ℂ × ℂ × ℂ × ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin 4) :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [Module.finrank_prod])).toContinuousLinearEquiv
  let e := Submission.Obl.ProjectiveSpace__threeSpaceIntegralHomology.projectiveHomeo L
  exact realizes_map h₃ (ContinuousMap.ofClass e) (fun v ↦
    ⟨v.comp (ContinuousMap.ofClass e.symm),fun p ↦ congrArg v (e.symm_apply_apply p)⟩)

end
end Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop
