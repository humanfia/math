import Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel.Faces
import Submission.Obl.Piccirillo__shearedDoubleZeroExact.Exact

/-! A cycle with zero marked coefficient lives in the subcomplex with a raised
positive crossing. Exactness there supplies a filling on the original face. -/

namespace Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel

open Submission.Lib.BraidLee Submission.Lib.LeeSaddles
open Submission.Obl.Piccirillo__shearedDoubleZeroExact
open Submission.Obl.Piccirillo__leeBoundariesAreCycles
open scoped Classical
noncomputable section

abbrev Block := (cube braid).Block

local instance (P : Enhancement braid → Prop) (h : ℤ) : Fintype (Block P h) :=
  Fintype.ofFinite _

def mark : Enhancement braid := ⟨vertical, fun _ => false⟩

private theorem only_mark {a : Enhancement braid} (hn : ¬ Raised a.1)
    (hh : homDegree a = homDegree mark) (hq : quantumDegree a = quantumDegree mark) :
    a = mark := by
  obtain ⟨s,l⟩ := a
  let bits (r : Resolution braid) := Finset.univ.filter (fun j => r j = true)
  have sub : bits s ⊆ bits vertical := by
    intro j hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    cases hv : vertical j
    · exact (hn ⟨j,hv,(Finset.mem_filter.mp hj).2⟩).elim
    · rfl
  have card : ones s = ones vertical := by simpa [homDegree,mark] using hh
  rw [ones_bitCount,ones_bitCount] at card
  have eq : bits s = bits vertical := Finset.eq_of_subset_of_card_le sub card.ge
  have eqs : s = vertical := by
    funext j
    have mem := Finset.ext_iff.mp eq j
    simp only [bits, Finset.mem_filter, Finset.mem_univ, true_and] at mem
    exact Bool.eq_iff_iff.mpr mem
  subst s
  have cz : xCount mark = 0 := by simp [xCount,mark]
  have xl : xCount (b := braid) ⟨vertical,l⟩ = 0 := by
    unfold quantumDegree at hq
    dsimp only [mark] at hq cz
    omega
  apply congrArg (Sigma.mk vertical)
  funext c
  cases hc : l c with
  | false => rfl
  | true =>
    have : Nonempty {k // l k = true} := ⟨⟨c,hc⟩⟩
    have pos : 0 < Nat.card {k // l k = true} := Nat.card_pos
    exact (pos.ne' xl).elim

private theorem zero_before {a z : Enhancement braid} (nz : coefficient a z ≠ 0)
    {j : Crossing braid} (hj : z.1 j = false) : a.1 j = false :=
  Bool.eq_false_iff.mpr (fun ha => nz (Face.noBack ha hj))

private theorem raised_after {a z : Enhancement braid} (nz : coefficient a z ≠ 0)
    (h : Raised a.1) : Raised z.1 := by
  obtain ⟨j,hj,ha⟩ := h
  refine ⟨j,hj,?_⟩
  cases hz : z.1 j
  · have eq := zero_before nz hz
    simp [ha] at eq
  · rfl

/-- Both intermediate steps of a nonzero two-edge contribution remain in the
region. The upper bit conditions come from the source and the six zero
conditions come from the target. -/
private theorem between {a x z : Enhancement braid} (ha : Upper a) (hz : Upper z)
    (ax : coefficient a x ≠ 0) (xz : coefficient x z ≠ 0) : Upper x :=
  ⟨⟨fun h => ha.1.1 ⟨zero_before ax h.1, zero_before ax h.2⟩,
    fun k hk => zero_before xz (hz.1.2 k hk)⟩, raised_after ax ha.2⟩

theorem upper_square :
    (cube braid).mat Upper 0 1 * (cube braid).mat Upper (-1) 0 = 0 := by
  let (s : Resolution braid) := packetCircleFintype s
  ext z a
  change (∑ x : Block Upper 0, coefficient x.val z.val * coefficient a.val x.val) = 0
  refine Eq.trans ?_ (sum_coefficient_comp braid a.val z.val)
  apply Fintype.sum_of_injective (Subtype.val : Block Upper 0 → Enhancement braid)
    Subtype.val_injective
  · intro x outside
    by_contra hn
    obtain ⟨xz,ax⟩ := mul_ne_zero_iff.mp hn
    have deg := homDegree_of_coefficient_ne_zero ax
    have q₁ := quantumDegree_of_coefficient_ne_zero ax
    have q₂ := quantumDegree_of_coefficient_ne_zero xz
    have ah : homDegree a.val = -1 := a.property.2.1
    have aq : quantumDegree a.val = 1 := a.property.2.2
    have zq : quantumDegree z.val = 1 := z.property.2.2
    exact outside ⟨⟨x,between a.property.1 z.property.1 ax xz,
      by change homDegree x = 0; omega, by change quantumDegree x = 1; omega⟩, rfl⟩
  · intro x
    rfl

private def incl {h : ℤ} (a : Block Upper h) : Block Region h :=
  ⟨a.val, a.property.1.1, a.property.2⟩

private def extend {h : ℤ} (t : Block Upper h → ℚ) (a : Block Region h) : ℚ :=
  if e : Raised a.val.1 then t ⟨a.val, ⟨a.property.1,e⟩, a.property.2⟩ else 0

private theorem sum_incl {h : ℤ} (f : Block Region h → ℚ)
    (hf : ∀ a, ¬ Raised a.val.1 → f a = 0) :
    (∑ a : Block Upper h, f (incl a)) = ∑ a : Block Region h, f a := by
  apply Fintype.sum_of_injective incl (fun _ _ eq => Subtype.ext (congrArg (Subtype.val : Block Region h → _) eq))
  · intro a ha
    apply hf
    exact fun e => ha ⟨⟨a.val, ⟨a.property.1,e⟩,a.property.2⟩, Subtype.ext rfl⟩
  · intro a
    rfl

theorem fill (enough : (cube braid).Enough Upper) (u : Block Region 0) (hu : u.val = mark)
    (v : Block Region 0 → ℚ) (hv : ((cube braid).mat Region 0 1).mulVec v = 0)
    (vanishes : v u = 0) : ∃ t, ((cube braid).mat Region (-1) 0).mulVec t = v := by
  have off (a : Block Region 0) (ha : ¬ Raised a.val.1) : v a = 0 := by
    have eh : homDegree a.val = homDegree u.val := a.property.2.1.trans u.property.2.1.symm
    have eq : quantumDegree a.val = quantumDegree u.val := a.property.2.2.trans u.property.2.2.symm
    rw [hu] at eh eq
    have e : a = u := Subtype.ext ((only_mark ha eh eq).trans hu.symm)
    exact e ▸ vanishes
  have closed : ((cube braid).mat Upper 0 1).mulVec (fun a => v (incl a)) = 0 := by
    funext z
    exact (sum_incl (fun a : Block Region 0 => coefficient a.val z.val * v a)
      (fun a e => by rw [off a e, mul_zero])).trans (congrFun hv (incl z))
  obtain ⟨t,ht⟩ := GradedMatrix.exact_of_enough enough upper_square _ closed
  refine ⟨extend t,?_⟩
  funext z
  change (∑ a : Block Region (-1), coefficient a.val z.val * extend t a) = v z
  rw [← sum_incl (fun a : Block Region (-1) => coefficient a.val z.val * extend t a)
    (fun a e => by simp [extend,e])]
  have on (a : Block Upper (-1)) : extend t (incl a) = t a := by
    simp [extend,incl,a.property.1.2]
  simp only [on]
  by_cases e : Raised z.val.1
  · exact congrFun ht ⟨z.val, ⟨z.property.1,e⟩, z.property.2⟩
  · rw [off z e]
    apply Finset.sum_eq_zero
    intro a _
    have h : coefficient (incl a).val z.val = 0 :=
      not_ne_iff.mp (fun hn => e (raised_after hn a.property.1.2))
    rw [h,zero_mul]

end
end Submission.Obl.Piccirillo__shearedPositiveZeroMarkedKernel
