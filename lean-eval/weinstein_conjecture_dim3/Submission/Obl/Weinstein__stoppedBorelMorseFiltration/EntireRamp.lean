-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, EntireRamp.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.ReferenceTransport

/-! One physical trajectory from capped comparisons with bounded fillings. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.CappedSystem

open Set Filter Topology ActionFiltration
open Submission.Lib.FiniteMorseApproximation (Parameter)
open Submission.Lib.IsolatedRampIndex
open Submission.Lib.IsolatedRampIndex.FiniteIsolation
open Submission.Lib.IsolatedRampIndex.ExitQuotient
open Submission.Lib.ModTwoSingularChains
open scoped NNReal

variable {X : Type*} [TopologicalSpace X] (S : CappedSystem X)

def Crosses (p q : Parameter) (a b : ℝ) (x : X) : Prop :=
  let path := fun s => (S.ramps.ramp p q).evolve () 0 s x
  (∀ t, path t ∈ S.block) ∧ (∀ t ≤ 0, S.action p (path t) ≤ a) ∧
    ∀ t ≥ 1, b ≤ S.action q (path t)

private theorem cap_track {p q : Parameter} (n : ℝ≥0) {v : S.Space p}
    (hi : v ∉ (S.filtration p).exit) (ho : S.capMap p q n v ∉ (S.filtration q).exit) :
    let R := S.ramps.ramp p q
    let a := RampProcess.capLeft S.T n
    let b := RampProcess.capRight 1 S.T n
    ∃ y : X, (∀ t ∈ Icc a b, R.evolve () 0 t y ∈ S.block) ∧
      S.action p (R.evolve () 0 a y) = (S.filtration p).action v ∧
      S.action q (R.evolve () 0 b y) = (S.filtration q).action (S.capMap p q n v) := by
  let U := S.caps p q
  let R := S.ramps.ramp p q
  let a := RampProcess.capLeft S.T n
  let b := RampProcess.capRight 1 S.T n
  obtain ⟨x,hx,rfl,hend,_⟩ := U.track S.time_nonneg S.closed
    (show U.timeMap _ _ (n,v) ≠ point _ from ho)
  refine ⟨R.evolve () a 0 x.val,fun t ht => ?_,?_,?_⟩
  · rw [R.trans]
    have h := hx (t-a) ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 a⟩
    change R.evolve () a (a+(t-a)) x.val ∈ S.block at h
    simpa only [add_sub_cancel] using h
  · rw [R.trans,R.refl]
    exact (action_include (S.action p) x (fun he => hi (include_of_exit he))).symm
  · rw [R.trans]
    change S.action q (R.evolve () a b x.val) =
      FiniteIsolation.action _ _ _ (S.action q) (U.timeMap S.time_nonneg S.closed (n,includePoint _ x))
    rw [hend,action_include _ _ (fun e => ho (hend.trans (include_of_exit e)))]
    change S.action q (R.evolve () a b x.val) = S.action q (R.evolve () a (a+(b-a)) x.val)
    rw [add_sub_cancel]

/-- Strict approximations at each pair of capped endpoints extend to weak
one-sided action bounds throughout the two autonomous tails. -/
theorem entire {p q : Parameter} {c u v : ℝ} (h : S.LegBound p q c) (hc : u+c ≤ v)
    {k : ℕ} {z : Chains (S.Space p) (k+1)} {w : Chains (S.Space q) (k+1)}
    (hz : z ∈ (S.filtration p).cycles u (k+1))
    (hw : inducedChain (S.map p q) (k+1) z - w ∈ (S.filtration q).bounds v (k+1))
    (hb : BddBelow ((S.filtration q).levels v w)) :
    ∃ y, S.Crosses p q ((S.filtration p).value u z) ((S.filtration q).value v w) y := by
  let R := S.ramps.ramp p q
  let path (t : ℝ) (y : X) := R.evolve () 0 t y
  let left := (S.filtration p).value u z
  let right := (S.filtration q).value v w
  let ε (n : ℕ) := ((n:ℝ)+1)⁻¹
  have he (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have lim : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1:ℝ))))
  let a (n : ℕ) := RampProcess.capLeft S.T n
  let b (n : ℕ) := RampProcess.capRight 1 S.T n
  have ha (n : ℕ) : a n ≤ -(n:ℝ) := by
    simp only [a,RampProcess.capLeft,NNReal.coe_natCast]; linarith [S.time_nonneg]
  have h₀ (n : ℕ) : a n ≤ 0 := (ha n).trans (neg_nonpos.mpr (Nat.cast_nonneg _))
  have h₁ (n : ℕ) : 1 ≤ b n := by dsimp [b,RampProcess.capRight]; linarith [S.time_nonneg]
  have hcover (t : ℝ) : ∀ᶠ n in atTop, t ∈ Icc (a n) (b n) := by
    obtain ⟨m,hm⟩ := exists_nat_ge |t|
    filter_upwards [eventually_ge_atTop m] with n hn
    have hm' : |t| ≤ (n:ℝ) := hm.trans (by exact_mod_cast hn)
    refine ⟨(ha n).trans (by linarith [neg_abs_le t]),?_⟩
    simp only [b,RampProcess.capRight,NNReal.coe_natCast]
    linarith [le_abs_self t,S.time_nonneg]
  have finite (n : ℕ) : ∃ y, (∀ s ∈ Icc (a n) (b n), path s y ∈ S.block) ∧
      S.action p (path (a n) y) ≤ left+ε n ∧ right-ε n ≤ S.action q (path (b n) y) := by
    obtain ⟨x,hx,hl,hout,hr⟩ := (S.filtration p).crossing (S.filtration q) (S.cap_gain h n)
      hc (S.cap_class h hc hz hw n) ⟨_,(S.filtration p).mem_levels u hz.1⟩ hb
      (show left < left+ε n by linarith [he n]) (show right-ε n < right by linarith [he n])
    obtain ⟨y,hy,h₁,h₂⟩ := S.cap_track n hx hout
    exact ⟨y,hy,h₁.trans_le hl.le,hr.le.trans_eq h₂.symm⟩
  choose y hy hl hr using finite
  have hy₀ (n : ℕ) : y n ∈ S.block := by
    simpa [path,R.refl] using hy n 0 ⟨h₀ n,zero_le_one.trans (h₁ n)⟩
  let F := Ultrafilter.of (atTop : Filter ℕ)
  have hF : (F : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨x,_,hlim⟩ := S.compact.ultrafilter_le_nhds' (F.map y)
    (show ∀ᶠ n in F, y n ∈ S.block from .of_forall hy₀)
  have tend : Tendsto y (F : Filter ℕ) (𝓝 x) := hlim
  have hpath (t : ℝ) : Continuous (path t) :=
    R.continuous.comp (f := fun v : X => (((),(0:ℝ)),t,v)) (by fun_prop)
  have stay (t : ℝ) : path t x ∈ S.block := S.closed.mem_of_tendsto
    ((hpath t).continuousAt.tendsto.comp tend) ((hcover t).filter_mono hF |>.mono fun n hn => hy n t hn)
  refine ⟨x,stay,?_,?_⟩
  · intro t ht
    have hc' := ((S.action p).continuous.comp (hpath t)).continuousAt.tendsto.comp tend
    apply le_of_tendsto_of_tendsto hc' (show Tendsto (fun n => left+ε n) F (𝓝 left) from
      by simpa using (lim.mono_left hF).const_add left)
    filter_upwards [(hcover t).filter_mono hF] with n hn
    refine le_trans ?_ (hl n)
    have track (s : ℝ) (hs : s ≤ 0) :
        S.flow p (s-a n) (path (a n) (y n)) = path s (y n) :=
      (R.left () (a n) s _ (h₀ n) hs).symm.trans (R.trans () 0 (a n) s _)
    change S.action p (path t (y n)) ≤ _
    rw [← track t ht]
    apply S.descends p _ _ (sub_nonneg.mpr hn.1)
    intro d hd
    have hd' : a n+d ≤ t := by linarith [hd.2]
    have hh := hy n (a n+d) ⟨by linarith [hd.1],hd'.trans hn.2⟩
    rwa [← track _ (hd'.trans ht),add_sub_cancel_left] at hh
  · intro t ht
    have hc' := ((S.action q).continuous.comp (hpath t)).continuousAt.tendsto.comp tend
    apply le_of_tendsto_of_tendsto (show Tendsto (fun n => right-ε n) F (𝓝 right) from
      by simpa using (lim.mono_left hF).const_sub right) hc'
    filter_upwards [(hcover t).filter_mono hF] with n hn
    refine le_trans (hr n) ?_
    have track (s : ℝ) (hs : t ≤ s) :
        S.flow q (s-t) (path t (y n)) = path s (y n) :=
      (R.right () t s _ ht (ht.trans hs)).symm.trans (R.trans () 0 t s _)
    rw [← track (b n) hn.2]
    apply S.descends q _ _ (sub_nonneg.mpr hn.2)
    intro d hd
    have hd' : t ≤ t+d := by linarith [hd.1]
    have hh := hy n (t+d) ⟨hn.1.trans hd',by linarith [hd.2]⟩
    rwa [← track _ hd',add_sub_cancel_left] at hh

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.CappedSystem
