import Submission.Obl.Piccirillo__traceOfKirbyReductions.RationalMotion

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function Filter Metric LeanEval.KnotTheory
open Submission.Lib.ProjectedCurveSmoothing Submission.Obl.Piccirillo__projectVertexStep
open scoped Topology unitInterval

noncomputable section

/-- Along a line, all affine formulas that are active arbitrarily close
to the initial point have the same value there. Dividing their differences
from that value by the ray parameter gives a continuous finite-valued map. -/
theorem LinearGerms.comp_of_selection {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Finite ι] {p : ℝ → E} (gp : LinearGerms p) (f : E → F)
    (A : ι → E →ᵃ[ℝ] F) (ca : ∀ i, Continuous (A i)) (ct : Continuous (f ∘ p))
    (choice : ∀ s, ∃ i, f (p s) = A i (p s)) : LinearGerms (f ∘ p) := by
  classical
  intro s d
  obtain ⟨v,r,hr,straight⟩ := gp s d
  let g (h : ℝ) := f (p (s+h*d))
  have cg : Continuous g := ct.comp (continuous_const.add (continuous_id.mul continuous_const))
  have g0 : g 0 = f (p s) := by simp [g]
  have active (i) : ∀ᶠ h in 𝓝 (0:ℝ), g h = A i (p s + h • v) → f (p s) = A i (p s) := by
    by_cases e : f (p s) = A i (p s)
    · exact Eventually.of_forall fun _ _ => e
    have ne : g 0 ≠ A i (p s + (0:ℝ) • v) := by simpa only [g0,zero_smul,add_zero] using e
    have c : Continuous (fun h : ℝ => A i (p s + h • v)) := (ca i).comp (by fun_prop)
    filter_upwards [(cg.continuousAt.ne_iff_eventually_ne c.continuousAt).mp ne] with h hh
    exact fun z => (hh z).elim
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr active)
  let R := min r (δ/2)
  have hR : 0 < R := lt_min hr (by positivity)
  let S := Ioc 0 R
  let vel (h : ℝ) := h⁻¹ • (g h - f (p s))
  have velocities (h : ℝ) (hh : h ∈ S) : ∃ i, vel h = (A i).linear v := by
    obtain ⟨i,e⟩ := choice (s+h*d)
    change g h = A i _ at e
    rw [straight h ⟨hh.1.le,hh.2.trans (min_le_left ..)⟩] at e
    have hδ' : h < δ := (hh.2.trans (min_le_right ..)).trans_lt (by linarith)
    have base := ball (a := h) (by simpa [Real.dist_eq,abs_of_pos hh.1] using hδ') i e
    refine ⟨i,?_⟩
    dsimp only [vel]
    rw [e,base,add_comm (p s),← vadd_eq_add,(A i).map_vadd]
    simp [vadd_eq_add,hh.1.ne']
  have cvel : ContinuousOn vel S := ((continuous_id.continuousOn (s := S)).inv₀ (fun _ hx => hx.1.ne')).smul
    (cg.sub continuous_const).continuousOn
  have finite : (vel '' S).Finite := (finite_range (fun i => (A i).linear v)).subset
    (by rintro _ ⟨h,hh,rfl⟩; obtain ⟨i,e⟩ := velocities h hh; exact ⟨i,e.symm⟩)
  have singleton : (vel '' S).Subsingleton := by
    by_contra nt
    exact ((isPreconnected_Ioc.image vel cvel).infinite_of_nontrivial (not_subsingleton_iff.mp nt)) finite
  refine ⟨vel R,R,hR,?_⟩
  rintro h ⟨h0,hr'⟩
  rcases h0.eq_or_lt with rfl | hp
  · simp
  have e := singleton (mem_image_of_mem vel (show h ∈ S from ⟨hp,hr'⟩))
    (mem_image_of_mem vel (show R ∈ S from ⟨hR,le_rfl⟩))
  change g h = f (p s) + h • vel R
  rw [← e]
  dsimp only [vel]
  rw [smul_inv_smul₀ hp.ne']
  abel

/-- One straight-line deformation on a union of an arc and its protected set.
Only its restriction to that union enters the motion. -/
structure ArcDeformation (Q S T : Set R3) where
  map : R3 → R3
  continuous : ContinuousOn map (S ∪ Q)
  formulas : Finset (R3 →ᵃ[ℝ] R3)
  piecewise_affine : ∀ x ∈ S ∪ Q, ∃ A ∈ formulas, map x = A x
  fixed : EqOn map id Q
  image : map '' S = T
  injective : ∀ t : I, InjOn (fun x => x + (t:ℝ) • (map x-x)) (S ∪ Q)

def ArcDeformation.frame {Q S T U : Set R3} (h : ArcDeformation (Q ∪ U) S T) :
    ArcDeformation Q (S ∪ U) (T ∪ U) := by
  have eq : (S ∪ U) ∪ Q = S ∪ (Q ∪ U) := by ext x; simp only [mem_union]; tauto
  exact ⟨h.map,eq ▸ h.continuous,h.formulas,eq ▸ h.piecewise_affine,h.fixed.mono subset_union_left,
    by rw [image_union,h.image,(h.fixed.mono subset_union_right).image_eq_self],
    fun t => eq ▸ h.injective t⟩

/-- Finite sequences of arc exchanges. Each elementary exchange records both
directions, so choices of starting clocks propagate through contractions too. -/
def ArcExchanges (Q : Set R3) (S T : Set R3) : Prop :=
  Relation.ReflTransGen (fun A B : Set R3 => Nonempty (ArcDeformation Q A B) ∧
    Nonempty (ArcDeformation Q B A)) S T

theorem ArcExchanges.refl {Q S : Set R3} : ArcExchanges Q S S := Relation.ReflTransGen.refl

theorem ArcExchanges.symm {Q S T : Set R3} (h : ArcExchanges Q S T) : ArcExchanges Q T S := by
  induction h with
  | refl => exact .refl
  | tail _ step prev => exact Relation.ReflTransGen.head step.symm prev

theorem ArcExchanges.trans {Q S T U : Set R3} (h : ArcExchanges Q S T) (k : ArcExchanges Q T U) :
    ArcExchanges Q S U := Relation.ReflTransGen.trans h k

theorem ArcExchanges.frame {Q S T U : Set R3} (h : ArcExchanges (Q ∪ U) S T) :
    ArcExchanges Q (S ∪ U) (T ∪ U) := by
  induction h with
  | refl => exact .refl
  | tail _ step prev =>
    exact Relation.ReflTransGen.tail prev ⟨step.1.map ArcDeformation.frame,step.2.map ArcDeformation.frame⟩

private theorem difference_germs {f g : ℝ → R3} (hf : LinearGerms f) (hg : LinearGerms g) :
    LinearGerms (fun s => g s-f s) := by
  intro s d
  obtain ⟨u,R,hr,f1⟩ := hf s d
  obtain ⟨v,r,hs,g1⟩ := hg s d
  refine ⟨v-u,min r R,lt_min hs hr,?_⟩
  intro h hh
  dsimp only
  rw [f1 h ⟨hh.1,hh.2.trans (min_le_right ..)⟩,g1 h ⟨hh.1,hh.2.trans (min_le_left ..)⟩]
  module

private theorem ArcDeformation.lift {Q S T : Set R3} (h : ArcDeformation Q S T)
    {n : ℕ} (p : Fin n → ℝ → R3)
    (reg : ∀ i, RegularParameter (p i)) (pl : ∀ i, LinearGerms (p i))
    (apart : Pairwise fun i j => Disjoint (range (p i)) (range (p j)))
    (inside : ∀ i, range (p i) ⊆ S ∪ Q) :
    let k i := h.map ∘ p i
    (∀ i, RegularParameter (k i)) ∧ (∀ i, LinearGerms (k i)) ∧
      (Pairwise fun i j => Disjoint (range (k i)) (range (k j))) ∧ EquivalentRounds univ p k := by
  let k (i) := h.map ∘ p i
  have ck (i) : Continuous (k i) := continuousOn_univ.mp (h.continuous.comp
    (reg i).cont.continuousOn (fun x _ => inside i (mem_range_self x)))
  have germs (i) : LinearGerms (k i) := (pl i).comp_of_selection h.map (fun L : h.formulas => L.val)
    (fun L => L.val.continuous_of_finiteDimensional) (ck i) (fun s => by
      obtain ⟨L,hL,e⟩ := h.piecewise_affine _ (inside i (mem_range_self s)); exact ⟨⟨L,hL⟩,e⟩)
  let F (t : I) (i : Fin n) (s : ℝ) := p i s + (t:ℝ) • (k i s-p i s)
  have corners (i) : MovingCorners (fun t => F t i) := movingCorners_of_linear _ continuous_subtype_val (pl i)
    (difference_germs (pl i) (germs i))
  have per (t i) : Periodic (F t i) period := (reg i).per.comp (fun x => x + (t:ℝ) • (h.map x-x))
  have inj (t i) : InjOn (F t i) (Ico 0 period) := (h.injective t).comp (reg i).inj
    (fun x _ => inside i (mem_range_self x))
  have hd (t) : Pairwise fun i j => Disjoint (range (F t i)) (range (F t j)) := by
    intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨z,e⟩
    exact disjoint_left.mp (apart ne) (mem_range_self s) ⟨z,(h.injective t)
      (inside j (mem_range_self z)) (inside i (mem_range_self s)) e⟩
  have hc (i) : Continuous (fun z : I × ℝ => F z.1 i z.2) :=
    ((reg i).cont.comp continuous_snd).add ((continuous_subtype_val.comp continuous_fst).smul
      (((ck i).sub (reg i).cont).comp continuous_snd))
  have last : F 1 = k := by funext i s; simp [F]
  have first : F 0 = p := by funext i s; simp [F]
  obtain ⟨r,hr,move⟩ := move_mollified F hc per inj (fun i =>
    (corners i).projected (fun t => per t i) (fun t => inj t i)) hd isOpen_univ (fun _ _ => subset_univ _)
  change (∀ i, RegularParameter (k i)) ∧ _ ∧ _ ∧ EquivalentRounds univ p k
  refine ⟨fun i => ?_,germs,by simpa only [last] using hd 1,r,hr,fun φ small => ?_⟩
  · rw [← congrFun last i]
    exact (corners i).regular ((hc i).comp (continuous_const.prodMk continuous_id)) (per 1 i) (inj 1 i)
  · simpa only [comp_def,first,last] using CarriesIn.of_compact_move (move φ small 0 1)

/-- A finite sequence acts on every labelled PL link it contains. The single
map given here records the labels and the protected portion through all the steps. -/
theorem ArcExchanges.lift {Q S T : Set R3} (h : ArcExchanges Q S T) {n : ℕ}
    (p : Fin n → ℝ → R3) (reg : ∀ i, RegularParameter (p i)) (pl : ∀ i, LinearGerms (p i))
    (apart : Pairwise fun i j => Disjoint (range (p i)) (range (p j)))
    (inside : ∀ i, range (p i) ⊆ S ∪ Q) :
    ∃ e : R3 → R3, EqOn e id Q ∧ e '' S = T ∧
      (∀ i, RegularParameter (e ∘ p i)) ∧ (∀ i, LinearGerms (e ∘ p i)) ∧
      (Pairwise fun i j => Disjoint (range (e ∘ p i)) (range (e ∘ p j))) ∧
      EquivalentRounds univ p (fun i => e ∘ p i) := by
  induction h with
  | refl =>
    refine ⟨id,fun _ _ => rfl,image_id _,reg,pl,apart,?_⟩
    exact retime_link _ _ reg reg (fun _ => rfl) apart isOpen_univ (fun _ => subset_univ _)
  | @tail V U _ step ih =>
    obtain ⟨e,hQ,hS,r,g,a,k⟩ := ih
    obtain ⟨j⟩ := step.1
    have inc (i) : range (e ∘ p i) ⊆ V ∪ Q := by
      rw [range_comp,← hS,← hQ.image_eq_self,← image_union]
      exact image_mono (inside i)
    obtain ⟨r',g',a',k'⟩ := j.lift _ r g a inc
    refine ⟨j.map ∘ e,fun x hx => by simp [hQ hx,j.fixed hx],by rw [image_comp,hS,j.image],
      r',g',a',k.trans k'⟩

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
