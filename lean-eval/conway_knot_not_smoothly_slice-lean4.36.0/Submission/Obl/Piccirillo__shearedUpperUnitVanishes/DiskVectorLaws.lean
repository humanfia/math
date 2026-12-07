-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskVectorLaws.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskVectorPrograms
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSignature

/- Ported from this LOT tree, o134/x0351, d08cc0d, DiskVectorLaws.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Vectors
open DiskValue

theorem vertical_sound {n a b c f g : ℕ} {ts : List (ℕ × ℤ)} (ok : vertical n a b c f g ts = true) :
    checkTriple n a b c f g ts = true := by
  let C := Cover.geometry n a c
  by_cases hw : C.roots.size ≤ 8
  · change (if C.roots.size ≤ 8 then _ else _) = true at ok
    rw [ite_eq_left hw] at ok
    obtain ⟨hC,h⟩ := Bool.and_eq_true_iff.mp ok
    apply Bool.and_eq_true_iff.mpr
    refine ⟨hC,List.all_eq_true.mpr ?_⟩
    intro d hd
    have lt := List.mem_range.mp hd
    have cols := column_at (n := n) C hw lt
    exact decide_eq_true (agrees_at h (map_at _ (evalRow_at lt cols a c ts))
      (map_at _ (zip_at Weight.mul (mono_at lt cols a b f) (mono_at lt cols b c g))))
  · simpa only [vertical,show ¬ (Cover.geometry n a c).roots.size ≤ 8 from hw,ite_false] using ok

theorem verticalSlot_sound {s : Products.Stage} {i : ℕ} (ok : verticalSlot s i = true) :
    Products.colorSlot s i = true := by
  change (if entry s.slots i = 0 then true else _) = true
  by_cases h : entry s.slots i = 0
  · exact ite_eq_left h
  · simp only [verticalSlot,h,ite_false] at ok
    rw [ite_eq_right h]
    exact vertical_sound ok

theorem portMask_at {n w d : ℕ} (hd : d < 2^w) {cols : PortBits n} {φ : Color n} (hc : At cols d φ)
    (s : Joint.Side) (free i : ℕ) : (portMask w cols s free i).testBit d = s.color φ free i := by
  unfold portMask Joint.Side.color
  dsimp only
  split <;> rename_i h
  · exact hc _
  · cases e : free.testBit (s.selector.getD i 0 - n) <;> simp [Parity.full,hd]

theorem jointTerm_at (l : Layout) (a b r s f x y : ℕ) (A B : Joint.Side) {w d : ℕ}
    (hd : d < 2^w) {cols : PortBits l.outerPorts.length} {φ : Color l.outerPorts.length} (hc : At cols d φ)
    (u v : ℕ) : Holds (jointTerm l a b r s f x y A B w cols u v) d
      (Joint.summand l a b r s f x y A B φ u v) := by
  let ca := portMask w cols A u
  let cb := portMask w cols B v
  let p := A.color φ u
  have old : At (n := l.oldSize) (fun i => ca i.val) d (fun i => p i.val) :=
    fun i => portMask_at hd hc A u i.val
  have leaf : At (n := l.size-l.oldSize) (fun i => ca (l.oldSize+i.val)) d (fun i => p (l.oldSize+i.val)) :=
    fun i => portMask_at hd hc A u (l.oldSize+i.val)
  let test := meet w (fun i => eqMask w (ca i) (cb i)) (List.range l.size)
  have matchAt : test.testBit d = (List.range l.size).all (fun i => p i == B.color φ v i) := by
    simp only [test,meet_at hd,eqMask_at hd,ca,cb,p,portMask_at hd hc]
  let mulTerms := fun p q : Weight => (((tensorWeight false B.count v y).mul p).mul q).mul (tensorWeight true A.count u x)
  have om := mono_at hd old a b f
  have lm := mono_at hd leaf r s 0
  rw [signature_at] at om lm
  have z := branch_at (bits := test) hd (zip_at mulTerms om lm) (const_at hd Weight.zero)
  rw [matchAt] at z
  exact z

private theorem sumMap_at {w d : ℕ} (hd : d < 2^w) {α : Type} (xs : List α)
    (f : α → Cells Coefficients) (v : α → Coefficients) (h : ∀ i, Holds (f i) d (v i)) :
    Holds (sumCells w (xs.map f)) d (Coefficients.total (xs.map v)) := by
  induction xs with
  | nil => exact const_at hd _
  | cons i xs ih => exact zip_at Coefficients.add (h i) ih

theorem jointAt_sound (l : Layout) (a b r s f x y : ℕ) (A B : Joint.Side) {w d : ℕ}
    (hd : d < 2^w) {cols : PortBits l.outerPorts.length} {φ : Color l.outerPorts.length} (hc : At cols d φ)
    (terms : List (ℕ × ℕ × ℤ)) (ok : jointAt l a b r s f x y A B w cols terms = true) :
    Joint.colorCheck l a b r s f x y A B terms φ = true := by
  let row := terms.filterMap (fun (i,k,z) => if i = x then some (k,z) else none)
  have out := map_at (fun u : Weight => (u.scaleBy (2^(A.count+B.count))).coefficients)
    (evalRow_at hd hc A.matching B.matching row)
  let pairs := (List.range (2^A.count)).flatMap (fun u => (List.range (2^B.count)).map (Prod.mk u))
  have rhs := sumMap_at hd pairs (fun q => map Weight.coefficients
    (jointTerm l a b r s f x y A B w cols q.1 q.2)) (fun q =>
    (Joint.summand l a b r s f x y A B φ q.1 q.2).coefficients) (fun q => map_at _ (jointTerm_at l a b r s f x y A B hd hc q.1 q.2))
  simp only [pairs,List.map_flatMap,List.map_map,Function.comp_def] at rhs
  exact decide_eq_true (agrees_at ok out rhs)

theorem joint_sound (l : Layout) (a b r s f y : ℕ) (A B : Joint.Side) (terms : List (ℕ × ℕ × ℤ))
    (ok : joint l a b r s f y A B terms = true) : Joint.liftCheck l a b r s f y A B terms = true := by
  let C := Cover.geometry l.outerPorts.length A.matching B.matching
  by_cases hw : C.roots.size ≤ 8
  · change (if C.roots.size ≤ 8 then _ else _) = true at ok
    rw [ite_eq_left hw] at ok
    obtain ⟨hC,h⟩ := Bool.and_eq_true_iff.mp ok
    refine Bool.and_eq_true_iff.mpr ⟨hC,List.all_eq_true.mpr ?_⟩
    intro x hx
    apply List.all_eq_true.mpr
    intro d hd
    exact jointAt_sound _ _ _ _ _ _ _ _ _ _ (List.mem_range.mp hd)
      (column_at C hw (List.mem_range.mp hd)) _ (List.all_eq_true.mp h x hx)
  · simpa only [joint,show ¬ (Cover.geometry _ _ _).roots.size ≤ 8 from hw,ite_false] using ok

theorem jointEntry_sound (c : Crossing) (l : Layout) (books : Lookups) (i : ℕ)
    (h : jointEntry c l books i = true) : Joint.entryCheck c l books i = true :=
  joint_sound _ _ _ _ _ _ _ _ _ _ h

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.Vectors
