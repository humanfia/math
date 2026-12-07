import Submission.Obl.qsec_triangle_average_isotopy.Isotopy

open LeanEval.KnotTheory.Quadrisecant
open Module

namespace Submission.Obl.qsec_triangle_average_isotopy

noncomputable def columns (u v : Space) : (ℝ × ℝ) →L[ℝ] Space :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v

lemma columns_apply (u v : Space) (x : ℝ × ℝ) :
    columns u v x = x.1 • u + x.2 • v := rfl

lemma pair_iff (u v : Space) :
    LinearIndependent ℝ ![u,v] ↔ v ≠ 0 ∧ u ∉ Submodule.span ℝ {v} := by
  simp only [linearIndependent_fin2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Submodule.mem_span_singleton, not_exists]

lemma columns_injective {u v : Space} (h : LinearIndependent ℝ ![u,v]) :
    Function.Injective (columns u v) := by
  intro a b hab
  have he : (a.1 - b.1) • u + (a.2 - b.2) • v = 0 := by
    change a.1 • u + a.2 • v = b.1 • u + b.2 • v at hab
    calc
      _ = (a.1 • u + a.2 • v) - (b.1 • u + b.2 • v) := by module
      _ = 0 := sub_eq_zero.mpr hab
  have hz := Fintype.linearIndependent_iff.mp h ![a.1 - b.1, a.2 - b.2]
    (by simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using he)
  exact Prod.ext (sub_eq_zero.mp (hz 0)) (sub_eq_zero.mp (hz 1))

lemma line_complement_pathConnected (v : Space) :
    IsPathConnected ((Submodule.span ℝ {v} : Set Space)ᶜ) := by
  apply isPathConnected_compl_of_one_lt_codim
  apply one_lt_rank_of_one_lt_finrank
  have hd := (Submodule.span ℝ {v}).finrank_quotient_add_finrank
  have hle : finrank ℝ (Submodule.span ℝ {v}) ≤ 1 := by
    simpa using finrank_span_le_card ({v} : Set Space)
  have hdim : finrank ℝ Space = 3 := by simp [Space]
  omega

lemma pair_join_fixed_right {u v w : Space}
    (huv : LinearIndependent ℝ ![u,v]) (hwv : LinearIndependent ℝ ![w,v]) :
    JoinedIn {p : Space × Space | LinearIndependent ℝ ![p.1,p.2]} (u,v) (w,v) := by
  have h := (line_complement_pathConnected v).joinedIn u ((pair_iff u v).mp huv).2
    w ((pair_iff w v).mp hwv).2
  apply (h.map (show Continuous (fun x : Space => (x,v)) by fun_prop).continuousOn).mono
  rintro _ ⟨x, hx, rfl⟩
  exact (pair_iff x v).mpr ⟨((pair_iff u v).mp huv).1, hx⟩

lemma pair_join_fixed_left {u v w : Space}
    (huv : LinearIndependent ℝ ![u,v]) (huw : LinearIndependent ℝ ![u,w]) :
    JoinedIn {p : Space × Space | LinearIndependent ℝ ![p.1,p.2]} (u,v) (u,w) := by
  have h := pair_join_fixed_right (LinearIndependent.pair_symm_iff.mp huv)
    (LinearIndependent.pair_symm_iff.mp huw)
  apply (h.map continuous_swap.continuousOn).mono
  rintro _ ⟨x, hx, rfl⟩
  exact LinearIndependent.pair_symm_iff.mp hx

lemma pair_join {u v a b : Space} (huv : LinearIndependent ℝ ![u,v])
    (hab : LinearIndependent ℝ ![a,b]) :
    JoinedIn {p : Space × Space | LinearIndependent ℝ ![p.1,p.2]} (u,v) (a,b) := by
  classical
  have hle : finrank ℝ (Submodule.span ℝ {u,a}) ≤ 2 := by
    exact (finrank_span_le_card ({u,a} : Set Space)).trans (by simpa using Finset.card_insert_le u ({a} : Finset Space))
  have hne : Submodule.span ℝ {u,a} ≠ ⊤ := by
    intro htop
    rw [htop] at hle
    norm_num [Space] at hle
  obtain ⟨w, hw⟩ : ∃ w : Space, w ∉ Submodule.span ℝ {u,a} := by
    by_contra h
    apply hne
    apply top_unique
    intro x hx
    exact not_not.mp (not_exists.mp h x)
  have hwu : w ∉ Submodule.span ℝ {u} := fun he => hw
    (Submodule.span_mono (by simp : ({u} : Set Space) ⊆ {u,a}) he)
  have hwa : w ∉ Submodule.span ℝ {a} := fun he => hw
    (Submodule.span_mono (by simp : ({a} : Set Space) ⊆ {u,a}) he)
  have huw : LinearIndependent ℝ ![u,w] := LinearIndependent.pair_symm_iff.mpr
    ((pair_iff w u).mpr ⟨by simpa using huv.ne_zero 0, hwu⟩)
  have haw : LinearIndependent ℝ ![a,w] := LinearIndependent.pair_symm_iff.mpr
    ((pair_iff w a).mpr ⟨by simpa using hab.ne_zero 0, hwa⟩)
  exact (pair_join_fixed_left huv huw).trans
    ((pair_join_fixed_right huw haw).trans (pair_join_fixed_left haw hab))

lemma ellipse_family (U V : ℝ → Space) (hU : Continuous U) (hV : Continuous V)
    (hUV : ∀ s ∈ Set.Icc (0 : ℝ) 1, LinearIndependent ℝ ![U s,V s]) :
    Isotopic (fun t => Real.cos t • U 0 + Real.sin t • V 0)
      (fun t => Real.cos t • U 1 + Real.sin t • V 1) := by
  let H : ℝ → ℝ → Space := fun t s => Real.cos t • U s + Real.sin t • V s
  have hd (t s : ℝ) : HasDerivAt (fun t => H t s)
      (-Real.sin t • U s + Real.cos t • V s) t :=
    ((Real.hasDerivAt_cos t).smul_const (U s)).add
      ((Real.hasDerivAt_sin t).smul_const (V s))
  refine ⟨H, ?_, ?_, ?_, ?_, fun t => rfl, fun t => rfl⟩
  · exact ((Real.continuous_cos.comp continuous_fst).smul (hU.comp continuous_snd)).add
      ((Real.continuous_sin.comp continuous_fst).smul (hV.comp continuous_snd))
  · intro s
    exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  · simp_rw [(hd _ _).deriv]
    exact (((Real.continuous_sin.comp continuous_fst).neg).smul
      (hU.comp continuous_snd)).add
      ((Real.continuous_cos.comp continuous_fst).smul (hV.comp continuous_snd))
  · intro s hs
    simpa only [zero_add, columns_apply] using
      regular_circle.affine (columns (U s) (V s)) (columns_injective (hUV s hs)) 0

lemma ellipse_isotopic {u v : Space} (huv : LinearIndependent ℝ ![u,v]) :
    Isotopic (fun t => Real.cos t • u + Real.sin t • v) standardCircle := by
  let a : Space := !₂[1,0,0]
  let b : Space := !₂[0,1,0]
  have hab : LinearIndependent ℝ ![a,b] := by
    rw [linearIndependent_fin2]
    constructor
    · intro he
      have := congrArg (fun x : Space => x 1) he
      norm_num [b] at this
    · intro c he
      have := congrArg (fun x : Space => x 0) he
      norm_num [a,b] at this
  have hj := pair_join huv hab
  let P := hj.somePath
  have hP (s : ℝ) : LinearIndependent ℝ ![(P.extend s).1,(P.extend s).2] := by
    obtain ⟨t, ht⟩ := P.extend_range.subset (Set.mem_range_self s)
    rw [← ht]
    exact hj.somePath_mem t
  have h := ellipse_family (fun s => (P.extend s).1) (fun s => (P.extend s).2)
    P.continuous_extend.fst P.continuous_extend.snd (fun s _ => hP s)
  have hc : (fun t => Real.cos t • a + Real.sin t • b) = standardCircle := by
    funext t
    ext i
    fin_cases i <;> simp [a,b,standardCircle]
  simpa only [P, Path.extend_zero, Path.extend_one, hc] using h

lemma affine_ellipse_isotopic (L : (ℝ × ℝ) →L[ℝ] Space)
    (hL : Function.Injective L) (c : Space) :
    Isotopic (fun t => c + L (Real.cos t, Real.sin t)) standardCircle := by
  have hreg := regular_circle.affine L hL 0
  let H : ℝ → ℝ → Space := fun t s => (1 - s) • c + L (Real.cos t, Real.sin t)
  have hd (t s : ℝ) : HasDerivAt (fun t => H t s)
      (L (-Real.sin t, Real.cos t)) t :=
    (L.hasFDerivAt.comp_hasDerivAt t
      ((Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t))).const_add _
  have htrans : Isotopic (fun t => c + L (Real.cos t, Real.sin t))
      (fun t => L (Real.cos t, Real.sin t)) := by
    refine ⟨H, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((continuous_const.sub continuous_snd).smul continuous_const).add
        (L.continuous.comp ((Real.continuous_cos.comp continuous_fst).prodMk
          (Real.continuous_sin.comp continuous_fst)))
    · intro s
      exact contDiff_const.add (L.contDiff.comp regular_circle.1)
    · simp_rw [(hd _ _).deriv]
      exact L.continuous.comp (((Real.continuous_sin.comp continuous_fst).neg).prodMk
        (Real.continuous_cos.comp continuous_fst))
    · intro s hs
      exact regular_circle.affine L hL _
    · intro t
      simp [H]
    · intro t
      simp [H]
  have hbase : LinearIndependent ℝ (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ) := by
    rw [linearIndependent_fin2]
    constructor
    · simp
    · intro c h
      have := congrArg Prod.fst h
      norm_num at this
  have hpair : LinearIndependent ℝ ![L (1,0),L (0,1)] := by
    convert hbase.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr hL) using 1
    ext i
    fin_cases i <;> rfl
  have he (x y : ℝ) : L (x,y) = x • L (1,0) + y • L (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  apply htrans.trans
  rw [show (fun t => L (Real.cos t, Real.sin t)) =
    (fun t => Real.cos t • L (1,0) + Real.sin t • L (0,1)) from
      funext (fun t => he _ _)]
  exact ellipse_isotopic hpair

end Submission.Obl.qsec_triangle_average_isotopy
