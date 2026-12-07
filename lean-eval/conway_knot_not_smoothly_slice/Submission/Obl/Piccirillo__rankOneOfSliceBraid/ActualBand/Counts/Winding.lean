-- Adapted from this LOT tree, o011/x0328 at 6b9377e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Counts/Winding.lean.
-- Adapted from o108/x0243, Winding.lean at ec54978.
import Mathlib

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Counts

open Function Set Topology

noncomputable section

abbrev Turns := AddCircle (1 : ℝ)

def wrap {X : Type*} [TopologicalSpace X] : C(X,ℝ) →+ C(X,Turns) where
  toFun f := ⟨fun x => (f x : Turns), (AddCircle.continuous_mk' _).comp f.continuous⟩
  map_zero' := by ext x; rfl
  map_add' _ _ := by ext x; rfl

/-- Continuous circle maps modulo those admitting a continuous real lift. -/
abbrev Winding (X : Type*) [TopologicalSpace X] := C(X,Turns) ⧸ (wrap (X := X)).range

def HasLifts (X : Type*) [TopologicalSpace X] : Prop := Surjective (wrap (X := X))

theorem wrap_integer (n : ℤ) : ((n : ℝ) : Turns) = 0 :=
  (AddCircle.coe_eq_zero_iff _).mpr ⟨n, by simp⟩

private theorem integer_lift {X : Type*} [TopologicalSpace X] (f : C(X,ℝ))
    (hz : ∀ x, (f x : Turns) = 0) : ∃ n : C(X,ℤ), ∀ x, (n x : ℝ) = f x := by
  have integr (x) : ∃ n : ℤ, (n : ℝ) = f x := by
    simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff _).mp (hz x)
  choose n hn using integr
  have hc := Real.isClosedEmbedding_intCast.isEmbedding.isInducing.continuous_iff.mpr
    (show Continuous ((↑) ∘ n : X → ℝ) from f.continuous.congr (fun x => (hn x).symm))
  exact ⟨⟨n,hc⟩,hn⟩

/-- Two closed parts of a space. Their common components record the integer
jumps between local real lifts of a circle-valued function. -/
structure ClosedPair (X : Type*) [TopologicalSpace X] where
  A : Set X
  B : Set X
  closedA : IsClosed A
  closedB : IsClosed B
  cover : A ∪ B = univ

namespace ClosedPair

variable {X : Type*} [TopologicalSpace X] (P : ClosedPair X)

abbrev overlap := P.A ∩ P.B

theorem paste {Y : Type*} [TopologicalSpace Y] (a : C(P.A,Y)) (b : C(P.B,Y))
    (eq : ∀ x (ha : x ∈ P.A) (hb : x ∈ P.B), a ⟨x,ha⟩ = b ⟨x,hb⟩) :
    ∃ f : C(X,Y), f.restrict P.A = a ∧ f.restrict P.B = b := by
  classical
  have memB (x : X) (ha : x ∉ P.A) : x ∈ P.B :=
    (show x ∈ P.A ∪ P.B by rw [P.cover]; trivial).resolve_left ha
  let f (x : X) := if h : x ∈ P.A then a ⟨x,h⟩ else b ⟨x,memB x h⟩
  have left (x : P.A) : f x = a x := by simp [f,x.property]
  have right (x : P.B) : f x = b x := by
    by_cases h : x.val ∈ P.A
    · simpa [f,h] using eq x.val h x.property
    · simp [f,h]
  have hcA : ContinuousOn f P.A := continuousOn_iff_continuous_domRestrict.mpr (a.continuous.congr (fun x => (left x).symm))
  have hcB : ContinuousOn f P.B := continuousOn_iff_continuous_domRestrict.mpr (b.continuous.congr (fun x => (right x).symm))
  have cont := hcA.union_of_isClosed hcB P.closedA P.closedB
  rw [P.cover, continuousOn_univ] at cont
  exact ⟨⟨f,cont⟩,ContinuousMap.ext left,ContinuousMap.ext right⟩

/-- Signed restriction from the two parts to their intersection. -/
def difference : (C(P.A,ℤ) × C(P.B,ℤ)) →ₗ[ℤ] C(P.overlap,ℤ) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun f => ⟨fun x => f.1 ⟨x.val,x.2.1⟩ - f.2 ⟨x.val,x.2.2⟩,
      (f.1.continuous.comp (continuous_subtype_val.subtype_mk (fun x : P.overlap => x.2.1))).sub
        (f.2.continuous.comp (continuous_subtype_val.subtype_mk (fun x : P.overlap => x.2.2)))⟩
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp; abel }

private def restriction : C(X,ℤ) →ₗ[ℤ] (C(P.A,ℤ) × C(P.B,ℤ)) :=
  AddMonoidHom.toIntLinearMap {
    toFun f := (f.restrict P.A,f.restrict P.B)
    map_zero' := rfl
    map_add' _ _ := rfl }

def restriction_equiv : C(X,ℤ) ≃ₗ[ℤ] LinearMap.ker P.difference := by
  let r := P.restriction.codRestrict (LinearMap.ker P.difference) (by
    intro f
    ext x
    exact sub_self _)
  apply LinearEquiv.ofBijective r
  constructor
  · intro f g he
    have eq := congrArg Subtype.val he
    ext x
    have hx : x ∈ P.A ∪ P.B := P.cover ▸ mem_univ _
    rcases hx with h | h
    · exact congrArg (fun k : C(P.A,ℤ) × C(P.B,ℤ) => k.1 ⟨x,h⟩) eq
    · exact congrArg (fun k : C(P.A,ℤ) × C(P.B,ℤ) => k.2 ⟨x,h⟩) eq
  · rintro ⟨⟨a,b⟩,h⟩
    obtain ⟨f,ha,hb⟩ := P.paste a b (fun x hx hy => sub_eq_zero.mp
      (congrArg (fun k : C(P.overlap,ℤ) => k ⟨x,hx,hy⟩) h))
    exact ⟨f, Subtype.ext (Prod.ext ha hb)⟩

variable [NormalSpace X]

/-- Two local real lifts of f, with difference m on the intersection. -/
def Represents (m : C(P.overlap,ℤ)) (f : C(X,Turns)) : Prop :=
  ∃ a b : C(X,ℝ), EqOn (wrap a) f P.A ∧ EqOn (wrap b) f P.B ∧
    ∀ x : P.overlap, a x.val - b x.val = m x

omit [NormalSpace X] in
private theorem class_eq {m f g} (h : P.Represents m f) (h' : P.Represents m g) :
    (f : Winding X) = g := by
  obtain ⟨a,b,ha,hb,hm⟩ := h
  obtain ⟨c,d,hc,hd,hm'⟩ := h'
  obtain ⟨l,lA,lB⟩ := P.paste ((-a+c).restrict P.A) ((-b+d).restrict P.B) (by
    intro x hx hy
    change -a x + c x = -b x + d x
    linarith only [hm ⟨x,hx,hy⟩,hm' ⟨x,hx,hy⟩])
  apply QuotientAddGroup.eq.mpr
  refine ⟨l,?_⟩
  ext x
  rcases (show x ∈ P.A ∪ P.B from P.cover ▸ mem_univ _) with hx | hx
  · have e : l x = -a x + c x := DFunLike.congr_fun lA ⟨x,hx⟩
    change ((l x : ℝ) : Turns) = -f x + g x
    rw [e, ← ha hx, ← hc hx]
    rfl
  · have e : l x = -b x + d x := DFunLike.congr_fun lB ⟨x,hx⟩
    change ((l x : ℝ) : Turns) = -f x + g x
    rw [e, ← hb hx, ← hd hx]
    rfl

private theorem realize (m : C(P.overlap,ℤ)) : ∃ f, P.Represents m f := by
  let n : C(P.overlap,ℝ) := ⟨fun x => (m x : ℝ), Real.isClosedEmbedding_intCast.continuous.comp m.continuous⟩
  obtain ⟨a,ha⟩ := n.exists_restrict_eq (P.closedA.inter P.closedB)
  have val (x : P.overlap) : a x.val = m x := DFunLike.congr_fun ha x
  obtain ⟨f,fA,fB⟩ := P.paste ((wrap a).restrict P.A) 0 (by
    intro x hx hy
    change ((a x : ℝ) : Turns) = 0
    rw [val ⟨x,hx,hy⟩,wrap_integer])
  refine ⟨f,a,0,fun x hx => (DFunLike.congr_fun fA ⟨x,hx⟩).symm,
    fun x hx => (DFunLike.congr_fun fB ⟨x,hx⟩).symm,fun x => ?_⟩
  simpa using val x

omit [NormalSpace X] in
private theorem Represents.add {m n f g} (h : P.Represents m f) (k : P.Represents n g) :
    P.Represents (m+n) (f+g) := by
  obtain ⟨a,b,ha,hb,hm⟩ := h
  obtain ⟨c,d,hc,hd,hn⟩ := k
  refine ⟨a+c,b+d,fun x hx => congrArg₂ (· + ·) (ha hx) (hc hx),
    fun x hx => congrArg₂ (· + ·) (hb hx) (hd hx),fun x => ?_⟩
  change a x.val + c x.val - (b x.val + d x.val) = ((m x + n x : ℤ) : ℝ)
  push_cast
  linarith only [hm x,hn x]

/-- The circle map obtained by gluing the given integer jumps. -/
def windingMap : C(P.overlap,ℤ) →ₗ[ℤ] Winding X :=
  AddMonoidHom.toIntLinearMap {
    toFun m := ((P.realize m).choose : Winding X)
    map_zero' := P.class_eq (P.realize 0).choose_spec
      (show P.Represents 0 0 from ⟨0,0,fun _ _ => rfl,fun _ _ => rfl,fun _ => by simp⟩)
    map_add' m n := P.class_eq (P.realize _).choose_spec
      (Represents.add P (P.realize m).choose_spec (P.realize n).choose_spec) }

theorem windingMap_surjective (lA : HasLifts P.A) (lB : HasLifts P.B) : Surjective P.windingMap := by
  intro c
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective (wrap (X := X)).range c
  obtain ⟨a0,ha0⟩ := lA (f.restrict P.A)
  obtain ⟨b0,hb0⟩ := lB (f.restrict P.B)
  obtain ⟨a,ha⟩ := a0.exists_restrict_eq P.closedA
  obtain ⟨b,hb⟩ := b0.exists_restrict_eq P.closedB
  have wa : EqOn (wrap a) f P.A := by
    intro x hx
    change ((a x : ℝ) : Turns) = f x
    have e : a x = a0 ⟨x,hx⟩ := DFunLike.congr_fun ha ⟨x,hx⟩
    rw [e]
    exact DFunLike.congr_fun ha0 ⟨x,hx⟩
  have wb : EqOn (wrap b) f P.B := by
    intro x hx
    change ((b x : ℝ) : Turns) = f x
    have e : b x = b0 ⟨x,hx⟩ := DFunLike.congr_fun hb ⟨x,hx⟩
    rw [e]
    exact DFunLike.congr_fun hb0 ⟨x,hx⟩
  obtain ⟨m,hm⟩ := integer_lift ((a-b).restrict P.overlap) (by
    intro x
    change ((a x.val - b x.val : ℝ) : Turns) = 0
    exact (AddCircle.coe_sub ..).trans (sub_eq_zero.mpr ((wa x.2.1).trans (wb x.2.2).symm)))
  exact ⟨m,P.class_eq (P.realize m).choose_spec ⟨a,b,wa,wb,fun x => (hm x).symm⟩⟩

theorem ker_windingMap : LinearMap.ker P.windingMap = LinearMap.range P.difference := by
  ext m
  constructor
  · intro h
    obtain ⟨l,hl⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
    obtain ⟨a,b,ha,hb,hm⟩ := (P.realize m).choose_spec
    have comp {U : Set X} {g : C(X,ℝ)} (hg : EqOn (wrap g) (P.realize m).choose U) :
        ∃ k : C(U,ℤ), ∀ x : U, (k x : ℝ) = g x.val - l x.val := by
      apply integer_lift ((g-l).restrict U)
      intro x
      exact (AddCircle.coe_sub ..).trans (sub_eq_zero.mpr ((hg x.property).trans
        (DFunLike.congr_fun hl x.val).symm))
    obtain ⟨i,hi⟩ := comp ha
    obtain ⟨j,hj⟩ := comp hb
    refine ⟨(i,j), ContinuousMap.ext fun x => ?_⟩
    change i ⟨x.val,x.2.1⟩ - j ⟨x.val,x.2.2⟩ = m x
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_sub,hi,hj,← hm]
    ring
  · rintro ⟨⟨i,j⟩,rfl⟩
    obtain ⟨a,ha⟩ := (⟨fun x => (i x : ℝ), Real.isClosedEmbedding_intCast.continuous.comp i.continuous⟩ : C(P.A,ℝ)).exists_restrict_eq P.closedA
    obtain ⟨b,hb⟩ := (⟨fun x => (j x : ℝ), Real.isClosedEmbedding_intCast.continuous.comp j.continuous⟩ : C(P.B,ℝ)).exists_restrict_eq P.closedB
    have va (x : P.A) : a x.val = (i x : ℝ) := DFunLike.congr_fun ha x
    have vb (x : P.B) : b x.val = (j x : ℝ) := DFunLike.congr_fun hb x
    apply P.class_eq (P.realize _).choose_spec (g := 0)
    refine ⟨a,b,fun x hx => ?_,fun x hx => ?_,fun x => ?_⟩
    · change ((a x : ℝ) : Turns) = 0
      rw [va ⟨x,hx⟩,wrap_integer]
    · change ((b x : ℝ) : Turns) = 0
      rw [vb ⟨x,hx⟩,wrap_integer]
    · rw [va ⟨x.val,x.2.1⟩, vb ⟨x.val,x.2.2⟩]
      exact (Int.cast_sub ..).symm

/-- Count global windings by the components of two liftable closed parts and
of their overlap. -/
theorem winding_count [Module.Finite ℤ C(P.A,ℤ)] [Module.Finite ℤ C(P.B,ℤ)]
    [Module.Free ℤ C(P.A,ℤ)] [Module.Free ℤ C(P.B,ℤ)]
    [Module.Finite ℤ C(P.overlap,ℤ)] (lA : HasLifts P.A) (lB : HasLifts P.B) :
    Module.finrank ℤ (Winding X) + (Module.finrank ℤ C(P.A,ℤ) + Module.finrank ℤ C(P.B,ℤ)) =
      Module.finrank ℤ C(P.overlap,ℤ) + Module.finrank ℤ C(X,ℤ) := by
  have h := P.windingMap.ker.finrank_quotient_add_finrank
  rw [(P.windingMap.quotKerEquivOfSurjective (P.windingMap_surjective lA lB)).finrank_eq,
    P.ker_windingMap] at h
  have k := P.difference.finrank_range_add_finrank_ker
  rw [← P.restriction_equiv.finrank_eq, Module.finrank_prod] at k
  omega

end ClosedPair
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Counts
