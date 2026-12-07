import Submission.Obl.Piccirillo__shearedDoubleZeroExact.Rank
import Submission.Obl.Piccirillo__shearedDoubleZeroExact.Saddle

namespace Submission.Obl.Piccirillo__shearedDoubleZeroExact
open Submission.Lib.BraidLee Submission.Lib.LeeSaddles
open scoped Classical
noncomputable section
variable {b : KnotBraid}

def cube (b : KnotBraid) : GradedMatrix (Enhancement b) := ⟨coefficient, homDegree, quantumDegree⟩

/-- The coordinates fixed in a face and the labels fixed on its isolated circles. -/
structure Face (b : KnotBraid) where
  bits : List (Crossing b × Bool)
  pins : List (Node b × Bool)

namespace Face
variable (F : Face b)
def Fits (s : Resolution b) := ∀ p ∈ F.bits, s p.1 = p.2
def Pinned (a : Enhancement b) := ∀ p ∈ F.pins, label a p.1 = p.2
def Mem (a : Enhancement b) := F.Fits a.1 ∧ F.Pinned a
def Free (j : Crossing b) := j ∉ F.bits.map Prod.fst
def fix (j : Crossing b) (v : Bool) : Face b := {F with bits := (j,v) :: F.bits}
def pin (p : Node b) (v : Bool) : Face b := {F with pins := (p,v) :: F.pins}

theorem fits_fix (j : Crossing b) (v : Bool) (s : Resolution b) :
    (F.fix j v).Fits s ↔ s j = v ∧ F.Fits s := by simp [fix,Fits]

theorem free_fix (j k : Crossing b) (v : Bool) :
    (F.fix j v).Free k ↔ k ≠ j ∧ F.Free k := by simp [fix,Free]

theorem mem_fix (j : Crossing b) (v : Bool) (a : Enhancement b) :
    (F.fix j v).Mem a ↔ a.1 j = v ∧ F.Mem a := by simp [Mem, and_assoc,fix,Pinned,Fits]

theorem mem_pin (p : Node b) (v : Bool) (a : Enhancement b) :
    (F.pin p v).Mem a ↔ label a p = v ∧ F.Mem a := by
  simp [Mem,pin,Pinned,Fits,and_left_comm]

structure Clean : Prop where
  distinct : ∀ s, F.Fits s → (F.pins.map (fun p => circleOf s p.1)).Nodup
  away : ∀ s, F.Fits s → ∀ p ∈ F.pins, ∀ j, F.Free j → ¬ Meets j s (circleOf s p.1)

def Good := F.Clean → (cube b).Enough F.Mem

theorem clean_fix (hc : F.Clean) (j : Crossing b) (v : Bool) : (F.fix j v).Clean where
  distinct s h := hc.distinct s ((F.fits_fix _ _ _).mp h).2
  away s h p hp k hk := hc.away s ((F.fits_fix _ _ _).mp h).2 p hp k ((F.free_fix _ _ _).mp hk).2

theorem clean_pin (hc : F.Clean) (p : Node b) (v : Bool)
    (apart : ∀ s, F.Fits s → ∀ u ∈ F.pins, circleOf s p ≠ circleOf s u.1)
    (away : ∀ s, F.Fits s → ∀ k, F.Free k → ¬Meets k s (circleOf s p)) :
    (F.pin p v).Clean where
  distinct s h := by
    simp only [pin,List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
    exact ⟨fun u hu he => apart _ h _ hu he.symm, hc.distinct _ h⟩
  away s h u hu j hj := by
    rcases List.mem_cons.mp hu with rfl|hu
    · exact away _ h _ hj
    exact hc.away _ h _ hu _ hj

theorem fits_update {j : Crossing b} (hf : F.Free j) {s : Resolution b} (hs : F.Fits s) (v : Bool) :
    F.Fits (Function.update s j v) := by
  intro p hp
  have h : p.1 ≠ j := by
    rintro eq; exact hf (eq ▸ List.mem_map_of_mem hp)
  simpa [Function.update_of_ne h] using hs _ hp

theorem pins_iff {a z : Enhancement b} {j : Crossing b} (hc : F.Clean) (hf : F.Free j)
    (h : F.Fits a.1) (hs : saddleLabels j a z) : F.Pinned a ↔ F.Pinned z := by
  have eq (p) (hp : p ∈ F.pins) := labels_off hs (hc.away _ h _ hp _ hf)
  exact ⟨fun H p hp => (eq p hp).symm.trans (H p hp),fun H p hp => (eq p hp).trans (H p hp)⟩

theorem noBack {a z : Enhancement b} {j : Crossing b} (ha : a.1 j = true) (hz : z.1 j = false) :
    coefficient a z = 0 := by
  by_contra hn
  obtain ⟨k,he,_⟩ := edgeOfCoeff hn
  by_cases h : j = k
  · subst k; simp_all [he.1]
  · have := he.2.2 j h; simp_all

theorem branch (j : Crossing b) (lo : (F.fix j false).Good) (hi : (F.fix j true).Good) : F.Good := by
  intro hc
  apply GradedMatrix.cut (L := (F.fix j false).Mem) (H := (F.fix j true).Mem)
  · intro a; simp only [mem_fix]; cases a.1 j <;> simp
  · intro a z ha hz
    exact noBack ((F.mem_fix ..).mp ha).1 ((F.mem_fix ..).mp hz).1
  · exact lo (F.clean_fix hc ..)
  · exact hi (F.clean_fix hc ..)

end Face

def PinRule (j : Crossing b) (v side : Bool) (a : Enhancement b) :=
  a.1 j = v → label a (corner j side) = v

private structure LabelPair {j : Crossing b} {s t : Resolution b} (v side : Bool)
    (he : cubeEdge j s t) : Prop where
  up : ∀ x : Circle s → Bool, PinRule j v side ⟨s,x⟩ →
    ∃! y : Circle t → Bool, PinRule j v side ⟨t,y⟩ ∧ saddleLabels j ⟨s,x⟩ ⟨t,y⟩
  down : ∀ y : Circle t → Bool, PinRule j v side ⟨t,y⟩ →
    ∃! x : Circle s → Bool, PinRule j v side ⟨s,x⟩ ∧ saddleLabels j ⟨s,x⟩ ⟨t,y⟩
  degree : ∀ x y, PinRule j v side ⟨s,x⟩ → PinRule j v side ⟨t,y⟩ →
    saddleLabels j ⟨s,x⟩ ⟨t,y⟩ → quantumDegree ⟨t,y⟩ = quantumDegree ⟨s,x⟩

private theorem labelPair {j : Crossing b} {s t : Resolution b} (he : cubeEdge j s t) (v side : Bool)
    (sep : ∀ r ∈ [s,t], r j = v → leftCircle j r ≠ rightCircle j r) : LabelPair v side he := by
  have on := ones_edge he
  cases v
  · have hn := sep s (by simp) he.1
    let O : Opening (s := s) (t := t) j side := ⟨he.2.2,hn,(source_circle_eq_toggle he).mpr hn⟩
    have hf (y : Circle t → Bool) : PinRule j false side ⟨t,y⟩ := by simp [PinRule,he.2.1]
    have hp (y : Circle t → Bool) : PinRule j false side ⟨s,O.extend false y⟩ :=
      fun _ => O.pin _ _
    constructor
    · intro x hx
      have eq := O.extend_erase (hx he.1)
      exact ⟨O.erase x, ⟨hf _, (O.merge_iff he (hx he.1)).mpr eq.symm⟩, fun y hy => by
        exact (O.erase_extend false y).symm.trans (congrArg O.erase ((O.merge_iff he (hx he.1)).mp hy.2).symm)⟩
    · intro y _
      exact ⟨_,⟨hp y,(O.merge_iff he (O.pin _ _)).mpr rfl⟩,fun x hx => (O.merge_iff he (hx.1 he.1)).mp hx.2⟩
    · intro x y hx _ hs
      obtain rfl := (O.merge_iff he (hx he.1)).mp hs
      have hc := (card_edge_of_source he).2 hn
      have hcnt := O.count_extend false y
      simp only [Bool.toNat_false,add_zero] at hcnt
      unfold quantumDegree
      dsimp only
      omega
  · have hn := sep t (by simp) he.2.1
    let O : Opening (s := t) (t := s) j side := ⟨fun k hk => (he.2.2 k hk).symm,hn,
      (source_circle_eq_toggle he).not.mp hn |> not_not.mp⟩
    have hf (x : Circle s → Bool) : PinRule j true side ⟨s,x⟩ := by simp [PinRule,he.1]
    have hp (x : Circle s → Bool) : PinRule j true side ⟨t,O.extend true x⟩ :=
      fun _ => O.pin _ _
    constructor
    · intro x _
      exact ⟨_,⟨hp x,(O.split_iff he (O.pin _ _)).mpr rfl⟩,fun y hy => (O.split_iff he (hy.1 he.2.1)).mp hy.2⟩
    · intro y hy
      have eq := O.extend_erase (hy he.2.1)
      exact ⟨O.erase y, ⟨hf _, (O.split_iff he (hy he.2.1)).mpr eq.symm⟩, fun x hx => by
        exact (O.erase_extend true x).symm.trans (congrArg O.erase ((O.split_iff he (hy he.2.1)).mp hx.2).symm)⟩
    · intro x y _ hy hs
      obtain rfl := (O.split_iff he (hy he.2.1)).mp hs
      have hc := (card_edge_of_source he).1 O.joint
      have hcnt := O.count_extend true x
      simp only [Bool.toNat_true] at hcnt
      unfold quantumDegree
      dsimp only
      omega

namespace Face
variable (F : Face b)
def Pivots (j : Crossing b) (v side : Bool) (a : Enhancement b) :=
  F.Mem a ∧ PinRule j v side a

theorem pivots (hc : F.Clean) (j : Crossing b) (hf : F.Free j) (v side : Bool)
    (sep : ∀ s, F.Fits s → s j = v → leftCircle j s ≠ rightCircle j s) :
    (cube b).Enough (F.Pivots j v side) := by
  have pair' {s t : Resolution b} (he : cubeEdge j s t) (hs : F.Fits s) (ht : F.Fits t) :=
    labelPair he v side (by
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact sep _ hs
      obtain rfl := List.mem_singleton.mp hr
      exact sep _ ht)
  have hom {s t : Resolution b} (he : cubeEdge j s t) (x : Circle s → Bool) (y : Circle t → Bool) :
      homDegree ⟨t,y⟩ = homDegree ⟨s,x⟩ + 1 := by
    simp [homDegree,ones_edge he]; omega
  apply GradedMatrix.pair (bit := fun a => a.1 j)
  · rintro ⟨s,x⟩ ⟨⟨hs,hp⟩,hx⟩ low
    let t := Function.update s j true
    have he : cubeEdge j s t := ⟨low,by simp [t],fun k hk => by simp [t,Function.update_of_ne hk]⟩
    have ht := F.fits_update hf hs true
    have lp := pair' he hs ht
    obtain ⟨y,⟨hy,hsad⟩,_⟩ := lp.up x hx
    exact ⟨⟨t,y⟩, ⟨⟨ht,(F.pins_iff hc hf hs hsad).mp hp⟩,hy⟩,he.2.1,hom he x y,
      lp.degree _ _ hx hy hsad,coeffOfEdge he hsad⟩
  · rintro ⟨t,y⟩ ⟨⟨ht,hp⟩,hy⟩ high
    let s := Function.update t j false
    have he : cubeEdge j s t := ⟨by simp [s],high,fun k hk => by simp [s,Function.update_of_ne hk]⟩
    have hs := F.fits_update hf ht false
    have lp := pair' he hs ht
    obtain ⟨x,⟨hx,hsad⟩,_⟩ := lp.down y hy
    exact ⟨⟨s,x⟩, ⟨⟨hs,(F.pins_iff hc hf hs hsad).mpr hp⟩,hx⟩,he.1,hom he x y,
      lp.degree _ _ hx hy hsad,coeffOfEdge he hsad⟩
  · rintro ⟨s,x⟩ ⟨s',x'⟩ ⟨t,y⟩ hx hx' hy l l' h nz nz'
    obtain ⟨he,hsad⟩ := saddleAt l h nz
    obtain ⟨he',hsad'⟩ := saddleAt l' h nz'
    have eq : s = s' := funext fun k => by
      by_cases hk : k = j
      · subst k; exact l.trans l'.symm
      exact (he.2.2 k hk).trans (he'.2.2 k hk).symm
    subst s'
    exact congrArg (Sigma.mk s) <|
      ((pair' he hx.1.1 hy.1.1).down y hy.2).unique ⟨hx.2,hsad⟩ ⟨hx'.2,hsad'⟩
  · rintro ⟨s,x⟩ ⟨t,y⟩ ⟨t',y'⟩ hx hy hy' l h h' nz nz'
    obtain ⟨he,hsad⟩ := saddleAt l h nz
    obtain ⟨he',hsad'⟩ := saddleAt l h' nz'
    have eq : t = t' := funext fun k => by
      by_cases hk : k = j
      · subst k; exact h.trans h'.symm
      exact (he.2.2 k hk).symm.trans (he'.2.2 k hk)
    subst t'
    exact congrArg (Sigma.mk t) <|
      ((pair' he hx.1.1 hy.1.1).up x hx.2).unique ⟨hy.2,hsad⟩ ⟨hy'.2,hsad'⟩

end Face
end
end Submission.Obl.Piccirillo__shearedDoubleZeroExact
