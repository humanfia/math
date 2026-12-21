/- Adapted from: here:o267
   session x0945, OwnInterceptMenus.lean,
   commits499d1f20 and7ad65833, with the finite-family extension developed here. -/
import Submission.Lib.K4PotentialGroupSources.HiddenError
import Submission.Lib.K4PotentialGroupSources.FiniteMenus
import Submission.Lib.K4ChartLifting.NormAngular
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripAtlas

namespace Submission.Lib.K4PotentialGroupSources.OwnInterceptMenus

open MvPolynomial Set

noncomputable section

open scoped BigOperators

def intercept (R : Quad) (P : MvPolynomial (Fin 3) ℝ) (start : ℝ) (l : Line) : ℝ :=
  eval (point l start) R - eval (fun j : Fin 3 => point l start j.castSucc) P

theorem continuous_intercept (R : Quad) (P : MvPolynomial (Fin 3) ℝ) (start : ℝ) :
    Continuous (intercept R P start) := by
  have hpoint : Continuous (fun l : Line => point l start) := by
    unfold point
    fun_prop
  have hbase : Continuous (fun l : Line => fun j : Fin 3 => point l start j.castSucc) := by
    exact continuous_pi fun j => (continuous_apply j.castSucc).comp hpoint
  exact (R.continuous_eval.comp hpoint).sub (P.continuous_eval.comp hbase)

theorem measurable_intercept (R : Quad) (P : MvPolynomial (Fin 3) ℝ) (start : ℝ) :
    Measurable (intercept R P start) :=
  (continuous_intercept R P start).measurable

/-- Original chart coefficient bounds give a finite ambient catalogue.
Its cardinality is deliberately absent from every prediction-list bound. -/
theorem finite_group_range_of_valid {W T M D : ℕ} {N κ depth : ℝ}
    {B : Fin W → ℝ} {Eworld : Fin W → Set Event}
    (p : Submission.Lib.K4PotentialStripAtlas.Narrowing.StripParent W T) (hp : p.Valid N M D κ depth B Eworld)
    (P : MvPolynomial (Fin 3) ℝ) {width : ℝ} (hw : 0 < width) :
    ∃ G : Finset ℤ, ∀ l ∈ p.trajectories,
      ⌊intercept p.test P p.start l / width⌋ ∈ G := by
  let f : (Fin 6 → ℝ) → ℝ := fun z => intercept p.test P p.start (0, z)
  have hf : Continuous f := (continuous_intercept p.test P p.start).comp
    (continuous_const.prodMk continuous_id)
  obtain ⟨C, hC⟩ := (isCompact_Icc :
    IsCompact (Icc (fun _ : Fin 6 => -(N ^ M)) (fun _ => N ^ M))).exists_bound_of_continuousOn
      hf.continuousOn
  refine ⟨Finset.Icc ⌊-C / width⌋ ⌊C / width⌋, ?_⟩
  intro l hl
  have hb := (hp.2.2.2.2.2.2.2.2.2.1 l hl).2.1
  have hz : l.2 ∈ Icc (fun _ : Fin 6 => -(N ^ M)) (fun _ => N ^ M) :=
    ⟨fun j => (abs_le.mp (hb j)).1, fun j => (abs_le.mp (hb j)).2⟩
  have hc : |intercept p.test P p.start l| ≤ C := by
    simpa only [f, intercept, point, Real.norm_eq_abs] using hC l.2 hz
  exact Finset.mem_Icc.mpr ⟨Int.floor_mono
    (div_le_div_of_nonneg_right (abs_le.mp hc).1 hw.le), Int.floor_mono
    (div_le_div_of_nonneg_right (abs_le.mp hc).2 hw.le)⟩

def observationPoint (B h : ℝ) (o : Observation) : Fin 4 → ℝ :=
  ![o.1 0, o.1 1, o.1 2, h * (o.2 : ℝ) / B]

def prediction (R : Quad) (P : MvPolynomial (Fin 3) ℝ) (B h : ℝ) (o : Observation) : ℝ :=
  eval (observationPoint B h o) R - eval (fun j : Fin 3 => o.1 j) P

theorem observed_residual_error (R : Quad) (hR : R.totalDegree ≤ 2)
    (P : MvPolynomial (Fin 3) ℝ) {K B aOld h : ℝ}
    (hK : 0 ≤ K) (hB : 0 < B) (haOld : 0 < aOld) (hh : 0 < h) (hsmall : h ≤ aOld)
    (x : Event)
    (hfirst : |eval (point x.1 x.2) (pderiv 3 R)| ≤ K * B)
    (hsecond : |eval (point x.1 x.2) (pderiv 3 (pderiv 3 R))| ≤ K * B ^ 2 / aOld) :
    |(eval (point x.1 x.2) R - eval (fun j : Fin 3 => point x.1 x.2 j.castSucc) P) -
      prediction R P B h (observe B h x)| ≤ 2 * K * h := by
  let w : ℝ := h * ((observe B h x).2 : ℝ)
  have hfloor : |B * point x.1 x.2 3 - w| ≤ h := by
    have hlo := (le_div_iff₀ hh).mp (Int.floor_le (B * point x.1 x.2 3 / h))
    have hhi := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (B * point x.1 x.2 3 / h))
    change |B * point x.1 x.2 3 - h * (⌊B * point x.1 x.2 3 / h⌋ : ℝ)| ≤ h
    rw [abs_le]
    constructor <;> nlinarith
  have hreplace := HiddenError.hidden_replacement_error R hR x w hK hB haOld hh.le hsmall
    hfloor hfirst hsecond
  have he : observationPoint B h (observe B h x) =
      Function.update (point x.1 x.2) (3 : Fin 4) (w / B) := by
    funext j
    fin_cases j <;> rfl
  have hb : (fun j : Fin 3 => (observe B h x).1 j) =
      (fun j : Fin 3 => point x.1 x.2 j.castSucc) := by
    funext j
    fin_cases j <;> rfl
  rw [prediction, he, hb, sub_sub_sub_cancel_right]
  exact hreplace

def menu (R : Quad) (P : MvPolynomial (Fin 3) ℝ) (B h width : ℝ)
    (o : Observation) : Finset ℤ :=
  Finset.Icc (⌊prediction R P B h o / width⌋ - 1) (⌊prediction R P B h o / width⌋ + 1)

theorem menu_card (R : Quad) (P : MvPolynomial (Fin 3) ℝ) (B h width : ℝ)
    (o : Observation) : (menu R P B h width o).card = 3 := by
  rw [menu, Int.card_Icc]
  omega

/-- A finite catalogue of parent/group source labels is filtered by the
actual three-code menu. The accepted recovered-list construction does not
charge for the ambient catalogue. -/
def labelMenu {α ι : Type*} [Fintype ι]
    (parent : ι → α) (group : ι → ℤ) (oldList : Finset α)
    (R : α → Quad) (P : α → MvPolynomial (Fin 3) ℝ) (B h width : α → ℝ)
    (o : Observation) : Finset ι :=
  Submission.Lib.K4PotentialGroupSources.FiniteMenus.recoveredCodeList
    (fun i => (parent i, group i)) id oldList
    (fun a => menu (R a) (P a) (B a) (h a) (width a) o)

theorem labelMenu_card {α ι : Type*} [Fintype ι]
    (parent : ι → α) (group : ι → ℤ)
    (hinj : Function.Injective fun i => (parent i, group i)) (oldList : Finset α)
    (R : α → Quad) (P : α → MvPolynomial (Fin 3) ℝ) (B h width : α → ℝ)
    (o : Observation) :
    (labelMenu parent group oldList R P B h width o).card ≤ 3 * oldList.card := by
  classical
  calc
    _ ≤ ∑ a ∈ oldList, (menu (R a) (P a) (B a) (h a) (width a) o).card :=
      Submission.Lib.K4PotentialGroupSources.FiniteMenus.card_recoveredCodeList_le_sum
        (fun i => (parent i, group i)) hinj id oldList _
    _ = _ := by simp [menu_card, Nat.mul_comm]

theorem mem_labelMenu {α ι : Type*} [Fintype ι]
    (parent : ι → α) (group : ι → ℤ) (oldList : Finset α)
    (R : α → Quad) (P : α → MvPolynomial (Fin 3) ℝ) (B h width : α → ℝ)
    (o : Observation) (i : ι) (hparent : parent i ∈ oldList)
    (hcode : group i ∈ menu (R (parent i)) (P (parent i))
      (B (parent i)) (h (parent i)) (width (parent i)) o) :
    i ∈ labelMenu parent group oldList R P B h width o := by
  exact (Submission.Lib.K4PotentialGroupSources.FiniteMenus.mem_recoveredCodeList
    _ _ _ _ i).mpr ⟨parent i, hparent, rfl, hcode⟩

/-- Literal own fits and actual native bounds predict at most THREE
intercept bins from the ORIGINAL terminal observation. No ambient range
of the polynomial or count of groups enters this bound. -/
theorem code_mem_menu (R : Quad) (hR : R.totalDegree ≤ 2)
    (P : MvPolynomial (Fin 3) ℝ) {K B aOld h width E c : ℝ}
    (hK : 0 ≤ K) (hB : 0 < B) (haOld : 0 < aOld) (hh : 0 < h) (hsmall : h ≤ aOld)
    (hw : 0 < width) (hbudget : E + 2 * K * h ≤ width) (x : Event)
    (hfirst : |eval (point x.1 x.2) (pderiv 3 R)| ≤ K * B)
    (hsecond : |eval (point x.1 x.2) (pderiv 3 (pderiv 3 R))| ≤ K * B ^ 2 / aOld)
    (hown : |eval (point x.1 x.2) R -
      eval (fun j : Fin 3 => point x.1 x.2 j.castSucc) P - c| ≤ E) :
    ⌊c / width⌋ ∈ menu R P B h width (observe B h x) := by
  have herr := observed_residual_error R hR P hK hB haOld hh hsmall x hfirst hsecond
  have hdist : |c - prediction R P B h (observe B h x)| ≤ width := by
    apply ((abs_sub_le c (eval (point x.1 x.2) R -
      eval (fun j : Fin 3 => point x.1 x.2 j.castSucc) P) _).trans
      (add_le_add (by simpa only [abs_sub_comm] using hown) herr)).trans hbudget
  have hquot : |c / width - prediction R P B h (observe B h x) / width| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos hw]
    exact (div_le_one hw).mpr hdist
  have hfloor := Submission.Lib.K4ChartLifting.Frame.floor_close
    (κ := (1 : ℝ)) (by norm_num) hquot
  norm_num only [Int.ceil_one] at hfloor
  rw [abs_le] at hfloor
  apply Finset.mem_Icc.mpr
  constructor <;> omega

/-- Actual original whole-block chart predicates supply the native
derivative bounds for the three-label intercept menu. -/
theorem code_mem_menu_of_valid {W T M D : ℕ} {N κ depth : ℝ}
    {B : Fin W → ℝ} {Eworld : Fin W → Set Event}
    (p : Submission.Lib.K4PotentialStripAtlas.Narrowing.StripParent W T) (hp : p.Valid N M D κ depth B Eworld)
    (P : MvPolynomial (Fin 3) ℝ) (hκ : 0 ≤ κ) (hB : 0 < B p.world)
    {h width E : ℝ} (hh : 0 < h) (hsmall : h ≤ Submission.Lib.K4XInterface.gδ N depth)
    (hw : 0 < width) (hbudget : E + 2 * κ * h ≤ width)
    (hfit : ∀ l ∈ p.trajectories, ∀ t ∈ Icc p.start (p.start + ((2 : ℝ) ^ T)⁻¹),
      |eval (point l t) p.test - eval (fun j : Fin 3 => point l t j.castSucc) P -
        intercept p.test P p.start l| ≤ E)
    (x : Event) (hx : x ∈ p.incidences) :
    ⌊intercept p.test P p.start x.1 / width⌋ ∈
      menu p.test P (B p.world) h width (observe (B p.world) h x) := by
  have hsupport := hp.2.2.2.2.2.2.2.2.2.2.1 x hx
  have hgeometry := (hp.2.2.2.2.2.2.2.2.2.1 x.1 hsupport.2.1).2.2 x.2 hsupport.2.2.1
  have hend : p.start + ((2 : ℝ) ^ T)⁻¹ =
      ((p.timeIndex.val + 1 : ℝ) / (2 : ℝ) ^ T) := by
    simp only [Submission.Lib.K4PotentialStripAtlas.Narrowing.StripParent.start]
    ring
  have ht : x.2 ∈ Icc p.start (p.start + ((2 : ℝ) ^ T)⁻¹) := by
    rw [hend]
    exact hsupport.2.2.1
  have hwidth : 0 < Submission.Lib.K4XInterface.gδ N depth := by
    unfold Submission.Lib.K4XInterface.gδ
    positivity
  exact code_mem_menu p.test hp.2.2.2.2.1 P hκ hB hwidth hh hsmall hw hbudget x
    hgeometry.2.2.1 hgeometry.2.2.2 (hfit x.1 hsupport.2.1 x.2 ht)

end

end Submission.Lib.K4PotentialGroupSources.OwnInterceptMenus
