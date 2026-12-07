import Submission.Obl.Piccirillo__shearedDoubleZeroExact.Face

namespace Submission.Obl.Piccirillo__shearedDoubleZeroExact
open Submission.Lib.BraidLee Submission.Lib.LeeSaddles
open scoped Classical
noncomputable section
variable {b : KnotBraid}

theorem meets_corner (s : Resolution b) (j : Crossing b) (d : Bool) :
    Meets j s (circleOf s (corner j d)) := by
  apply (meets_iff_source ..).mpr
  cases d <;> simp [corner]

namespace Face
attribute [local simp] fits_fix free_fix mem_fix mem_pin
variable (F : Face b)

def Away (p : Node b) := ∀ s, F.Fits s → ∀ k, F.Free k → ¬Meets k s (circleOf s p)

theorem free_edge {s t : Resolution b} (hs : F.Fits s) (ht : F.Fits t) {j : Crossing b}
    (he : cubeEdge j s t) : F.Free j := by
  rintro hj
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp hj
  have := (hs p hp).trans (ht p hp).symm
  rw [eq,he.1,he.2.1] at this
  contradiction

theorem same_label {a z : Enhancement b} (ha : F.Fits a.1) (hz : F.Fits z.1) {p : Node b}
    (away : F.Away p) (hn : coefficient a z ≠ 0) : label a p = label z p := by
  obtain ⟨j,he,hs⟩ := edgeOfCoeff hn
  exact labels_off hs (away _ ha _ (F.free_edge ha hz he))

theorem curl (j : Crossing b) (v side : Bool) (hf : F.Free j)
    (sep : ∀ s, (F.fix j v).Fits s → leftCircle j s ≠ rightCircle j s)
    (away : (F.fix j v).Away (corner j side))
    (rest : ((F.fix j v).pin (corner j side) (!v)).Good) : F.Good := by
  intro hc
  let K := (F.fix j v).pin (corner j side) (!v)
  have hk : K.Clean := (F.fix j v).clean_pin (F.clean_fix hc ..) _ _ (by
    intro s hs u hu eq
    exact hc.away _ ((F.fits_fix ..).mp hs).2 u hu j hf (eq ▸ meets_corner s j side)) away
  have piv := F.pivots hc j hf v side (fun s hs h => sep s ((F.fits_fix ..).mpr ⟨h,hs⟩))
  have memK (a) : K.Mem a ↔ label a (corner j side) = !v ∧ a.1 j = v ∧ F.Mem a := by
    simp [K]
  have part (a) : F.Mem a ↔ K.Mem a ∨ F.Pivots j v side a := by
    rw [memK]
    simp only [Pivots,PinRule]
    cases a.1 j <;> cases v <;> cases label a (corner j side) <;> simp
  have fixed {a z : Enhancement b} (ha : F.Mem a) (hz : F.Mem z) (h : a.1 j = v)
      (h' : z.1 j = v) (hn : coefficient a z ≠ 0) : label a (corner j side) = label z (corner j side) :=
    (F.fix j v).same_label ((F.fits_fix ..).mpr ⟨h,ha.1⟩)
      ((F.fits_fix ..).mpr ⟨h',hz.1⟩) away hn
  cases v
  · apply GradedMatrix.cut part _ (rest hk) piv
    intro a z ha hz
    obtain ⟨hzp,hzb,hzm⟩ := (memK z).mp hz
    change coefficient a z = 0
    cases hab : a.1 j with
    | true => exact noBack hab hzb
    | false =>
      by_contra hn
      have eq := fixed ha.1 hzm hab hzb hn
      rw [ha.2 hab,hzp] at eq
      contradiction
  · apply GradedMatrix.cut (fun a => (part a).trans or_comm) _ piv (rest hk)
    intro a z ha hz
    obtain ⟨hap,hab,ham⟩ := (memK a).mp ha
    change coefficient a z = 0
    cases hzb : z.1 j with
    | false => exact noBack hab hzb
    | true =>
      by_contra hn
      have eq := fixed ham hz.1 hab hzb hn
      rw [hap,hz.2 hzb] at eq
      contradiction

/-- The middle state of the bigon has a separate circle at bits (false,true).
The unit and X labels there belong to opposite pivot pairs. -/
theorem bigon (j k : Crossing b) (sj sk : Bool) (hne : j ≠ k) (fj : F.Free j) (fk : F.Free k)
    (geom : ∀ s, F.Fits s → s j = false → s k = true →
      leftCircle j s ≠ rightCircle j s ∧ leftCircle k s ≠ rightCircle k s ∧
      circleOf s (corner j sj) = circleOf s (corner k sk))
    (away : ((F.fix j false).fix k true).Away (corner j sj))
    (rest : ((F.fix j true).fix k false).Good) : F.Good := by
  intro hc
  let L := (F.fix j false).Pivots k true sk
  let H := (F.fix k true).Pivots j false sj
  let V := ((F.fix j true).fix k false).Mem
  have l (a) : L a ↔ (a.1 j = false ∧ F.Mem a) ∧
      (a.1 k = true → label a (corner k sk) = true) := by simp [L,Pivots,PinRule]
  have h (a) : H a ↔ (a.1 k = true ∧ F.Mem a) ∧
      (a.1 j = false → label a (corner j sj) = false) := by simp [H,Pivots,PinRule]
  have v (a) : V a ↔ a.1 k = false ∧ a.1 j = true ∧ F.Mem a := by simp [V]
  have lo : (cube b).Enough L := (F.fix j false).pivots (F.clean_fix hc ..) k
    (by simp [hne.symm,fk]) true sk (fun s hs hk =>
      (geom _ ((F.fits_fix ..).mp hs).2 ((F.fits_fix ..).mp hs).1 hk).2.1)
  have hi : (cube b).Enough H := (F.fix k true).pivots (F.clean_fix hc ..) j
    (by simp [hne,fj]) false sj (fun s hs hj =>
      (geom _ ((F.fits_fix ..).mp hs).2 hj ((F.fits_fix ..).mp hs).1).1)
  have mid : (cube b).Enough V := rest ((F.fix j true).clean_fix (F.clean_fix hc ..) ..)
  refine GradedMatrix.cut (L := L) (H := fun a => V a ∨ H a) ?_ ?_ lo ?_
  · intro a
    rw [l,v,h]
    by_cases hm : F.Mem a
    · simp only [hm,and_true,true_iff]
      cases hj : a.1 j <;> cases hk : a.1 k <;> simp
      have eq := congrArg a.2 (geom _ hm.1 hj hk).2.2
      change label a (corner j sj) = label a (corner k sk) at eq
      rw [eq]; cases label a (corner k sk) <;> simp
    · simp [hm]
  · intro a z ha hz
    obtain ⟨⟨zj,zm⟩,zl⟩ := (l z).mp hz
    rcases ha with va|ha
    · exact noBack ((v a).mp va).2.1 zj
    obtain ⟨⟨ak,am⟩,al⟩ := (h a).mp ha
    cases aj : a.1 j with
    | true => exact noBack aj zj
    | false =>
      cases zk : z.1 k with
      | false => exact noBack ak zk
      | true =>
        change coefficient a z = 0
        by_contra hn
        have eq := ((F.fix j false).fix k true).same_label (by simp [aj,ak,am.1]) (by simp [zj,zk,zm.1]) away hn
        have ez : label z (corner j sj) = label z (corner k sk) :=
          congrArg z.2 (geom _ zm.1 zj zk).2.2
        rw [al aj,ez,zl zk] at eq
        contradiction
  · exact GradedMatrix.cut (fun _ => Iff.rfl)
      (fun a z ha vz => noBack ((h a).mp ha).1.1 ((v z).mp vz).1) mid hi

end Face
end
end Submission.Obl.Piccirillo__shearedDoubleZeroExact
