-- Adapted from o011/x0019, b0b4384, MeridianPaths.lean (shared by x0085).
import Mathlib

namespace Submission.Obl.Piccirillo__distinguishedMeridiansOfPuncturedDisk.Meridians

open Set Function
open scoped unitInterval Topology

variable {X : Type*} [TopologicalSpace X]
abbrev PathClass (a b : X) := Path.Homotopic.Quotient a b

/-- A property of homotopy classes which is closed under composition may be
tested on paths subordinate to an open cover. -/
theorem path_induction_open {ι : Type*} (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (cov : ∀ x, ∃ i, x ∈ U i) (R : ∀ {x y : X}, PathClass x y → Prop)
    (refl : ∀ x, R (.refl x)) (trans : ∀ {x y z} {p : PathClass x y} {q : PathClass y z},
      R p → R q → R (p.trans q))
    (small : ∀ {x y : X} (p : Path x y) (i), range p ⊆ U i → R (.mk p))
    {x y : X} (p : Path x y) : R (.mk p) := by
  obtain ⟨t,h0,mon,⟨N,hN⟩,pieces⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun i => (ho i).preimage p.continuous)
    (fun a _ => mem_iUnion.mpr (cov (p a)))
  have induction (k : ℕ) : R (.mk (p.subpath 0 (t k))) := by
    induction k with
    | zero => rw [h0,Path.subpath_self]; exact refl _
    | succ k ih =>
      obtain ⟨i,hi⟩ := pieces k
      have h := small (p.subpath (t k) (t (k+1))) i (by
        rw [Path.range_subpath_of_le _ _ _ (mon k.le_succ)]; exact image_subset_iff.mpr hi)
      simpa using trans ih h
  have r := induction N
  rw [hN _ le_rfl,Path.subpath_zero_one] at r
  have cast_iff {a b a' b' : X} (γ : Path a b) (ha : a' = a) (hb : b' = b) :
      R (.mk (γ.cast ha hb)) ↔ R (.mk γ) := by subst a' b'; exact Iff.rfl
  exact (cast_iff p _ _).mp r

private theorem class_eq_in {S : Set X} (hs : IsSimplyConnected S) {x y : X}
    (p q : Path x y) (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S) : (.mk p : PathClass x y) = .mk q := by
  have hx : x ∈ S := p.source ▸ hp 0
  have hy : y ∈ S := p.target ▸ hp 1
  let lift (r : Path x y) (hr : ∀ t, r t ∈ S) : Path (⟨x,hx⟩ : S) ⟨y,hy⟩ :=
    ⟨⟨fun t => ⟨r t,hr t⟩,r.continuous.subtype_mk _⟩,Subtype.ext r.source,Subtype.ext r.target⟩
  let _ := hs.simplyConnectedSpace
  exact Path.Homotopic.Quotient.eq.mpr ((SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
    ⟨Subtype.val,continuous_subtype_val⟩)

noncomputable def withinPath {S : Set X} (hS : IsSimplyConnected S) {b a : X}
    (hb : b ∈ S) (ha : a ∈ S) : PathClass b a :=
  .mk ((hS.isPathConnected.joinedIn _ hb _ ha).somePath)

theorem withinPath_comp {S : Set X} (hS : IsSimplyConnected S) {b a a' : X}
    (hb : b ∈ S) (ha : a ∈ S) (ha' : a' ∈ S) (γ : Path a a') (hγ : range γ ⊆ S) :
    (withinPath hS hb ha).trans (.mk γ) = withinPath hS hb ha' := by
  let h := hS.isPathConnected.joinedIn _ hb _ ha
  let k := hS.isPathConnected.joinedIn _ hb _ ha'
  apply class_eq_in hS (h.somePath.trans γ) k.somePath _ k.somePath_mem
  intro t
  exact show _ ∈ S from (show range (h.somePath.trans γ) ⊆ S by
    rw [Path.trans_range]; exact union_subset (range_subset_iff.mpr h.somePath_mem) hγ) (mem_range_self t)

theorem withinPath_self {S : Set X} (hS : IsSimplyConnected S) {b : X} (hb : b ∈ S) :
    withinPath hS hb hb = .refl b :=
  class_eq_in hS _ (Path.refl b) (hS.isPathConnected.joinedIn _ hb _ hb).somePath_mem (fun _ => hb)

noncomputable def comparePaths {b x : X} (α β : PathClass b x) : FundamentalGroup X b := .of (α.trans β.symm)

theorem reverse_trans {a b c : X} (p : PathClass a b) (q : PathClass b c) :
    (p.trans q).symm = q.symm.trans p.symm := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  exact congrArg Path.Homotopic.Quotient.mk (Path.trans_symm p q)

theorem reverse_reverse {a b : X} (p : PathClass a b) : p.symm.symm = p := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  exact congrArg Path.Homotopic.Quotient.mk (Path.symm_symm p)

private theorem reverse_refl (a : X) : (Path.Homotopic.Quotient.refl a).symm = .refl a := rfl

theorem forward_cancel {a b c : X} (p : PathClass a b) (q : PathClass a c) :
    p.trans (p.symm.trans q) = q := by rw [← Path.Homotopic.Quotient.trans_assoc]; simp

theorem backward_cancel {a b c : X} (p : PathClass a b) (q : PathClass b c) :
    p.symm.trans (p.trans q) = q := by rw [← Path.Homotopic.Quotient.trans_assoc]; simp

/-- Switching the simply connected chart used to reach an overlap point
produces the same loop throughout each path component of the overlap. -/
theorem compare_within_constant {U V : Set X} (su : IsSimplyConnected U) (sv : IsSimplyConnected V)
    {b a c : X} (hb : b ∈ U ∩ V) (ha : a ∈ U ∩ V) (hc : c ∈ U ∩ V)
    (p : JoinedIn (U ∩ V) a c) :
    comparePaths (withinPath su hb.1 ha.1) (withinPath sv hb.2 ha.2) =
      comparePaths (withinPath su hb.1 hc.1) (withinPath sv hb.2 hc.2) := by
  let γ := p.somePath
  have hu := withinPath_comp su hb.1 ha.1 hc.1 γ (range_subset_iff.mpr fun t => (p.somePath_mem t).1)
  have hv := withinPath_comp sv hb.2 ha.2 hc.2 γ (range_subset_iff.mpr fun t => (p.somePath_mem t).2)
  rw [← hu,← hv]
  unfold comparePaths
  congr 1
  simp [reverse_trans,forward_cancel]

theorem compare_step {b x y : X} (α β : PathClass b x) (γ δ : PathClass x y) :
    (comparePaths α β)⁻¹ * comparePaths (α.trans γ) (β.trans δ) =
      comparePaths (α.trans (γ.trans δ.symm)) α := by
  unfold comparePaths
  rw [FundamentalGroup.mul_def,FundamentalGroup.inv_def]
  congr 1
  change (((α.trans γ).trans (β.trans δ).symm).trans (α.trans β.symm).symm) = _
  simp [reverse_trans,reverse_reverse,backward_cancel]

theorem compare_self {b x : X} (α : PathClass b x) : comparePaths α α = 1 := by
  simp [comparePaths,FundamentalGroup.one_def]

theorem withinPath_of_path {S : Set X} (hS : IsSimplyConnected S) {b a : X}
    (hb : b ∈ S) (ha : a ∈ S) (γ : Path b a) (hγ : range γ ⊆ S) :
    withinPath hS hb ha = .mk γ := by
  simpa only [withinPath_self,Path.Homotopic.Quotient.refl_trans] using (withinPath_comp hS hb hb ha γ hγ).symm

/-- For a union of two simply connected open sets, the changes of chart on
the overlap generate the whole fundamental group at any overlap basepoint. -/
theorem generate_two_charts {U V : Set X} (ou : IsOpen U) (ov : IsOpen V)
    (cov : ∀ x, x ∈ U ∨ x ∈ V) (su : IsSimplyConnected U) (sv : IsSimplyConnected V)
    {b : X} (hb : b ∈ U ∩ V) (H : Subgroup (FundamentalGroup X b))
    (changes : ∀ x, ∀ hx : x ∈ U ∩ V, comparePaths (withinPath su hb.1 hx.1) (withinPath sv hb.2 hx.2) ∈ H) :
    H = ⊤ := by
  classical
  let route (x : X) := if hx : x ∈ U then withinPath su hb.1 hx else withinPath sv hb.2 ((cov x).resolve_left hx)
  let R {x y : X} (p : PathClass x y) := comparePaths ((route x).trans p) (route y) ∈ H
  have rid (x : X) : R (.refl x) := by
    simpa [R,comparePaths,FundamentalGroup.one_def] using H.one_mem
  have comp {x y z : X} {p : PathClass x y} {q : PathClass y z} (hp : R p) (hq : R q) : R (p.trans q) := by
    have eq : comparePaths ((route x).trans (p.trans q)) (route z) =
        comparePaths ((route y).trans q) (route z) * comparePaths ((route x).trans p) (route y) := by
      unfold comparePaths
      rw [FundamentalGroup.mul_def]
      congr 1
      change _ = (((route x).trans p).trans (route y).symm).trans (((route y).trans q).trans (route z).symm)
      simp [backward_cancel]
    change comparePaths _ _ ∈ H
    rw [eq]; exact H.mul_mem hq hp
  have hU {x y : X} (p : Path x y) (hr : range p ⊆ U) : R (.mk p) := by
    have hx : x ∈ U := p.source ▸ hr (mem_range_self 0)
    have hy : y ∈ U := p.target ▸ hr (mem_range_self 1)
    change comparePaths ((route x).trans _) (route y) ∈ H
    simp [route,hx,hy,withinPath_comp su hb.1 hx hy p hr,comparePaths,← FundamentalGroup.one_def]
  have droute (x : X) (h : x ∈ V) : comparePaths (route x) (withinPath sv hb.2 h) ∈ H := by
    by_cases hx : x ∈ U
    · simpa [route,hx] using changes x ⟨hx,h⟩
    · simp [route,hx,comparePaths,← FundamentalGroup.one_def]
  have hV {x y : X} (p : Path x y) (hr : range p ⊆ V) : R (.mk p) := by
    have hx : x ∈ V := p.source ▸ hr (mem_range_self 0)
    have hy : y ∈ V := p.target ▸ hr (mem_range_self 1)
    let α := withinPath sv hb.2 hx
    let β := withinPath sv hb.2 hy
    have e : α.trans (.mk p) = β := withinPath_comp sv hb.2 hx hy p hr
    have c₁ := droute x hx
    have c₂ := H.inv_mem (droute y hy)
    have eq : comparePaths ((route x).trans (.mk p)) (route y) =
        (comparePaths (route y) β)⁻¹ * comparePaths (route x) α := by
      unfold comparePaths
      rw [FundamentalGroup.mul_def,FundamentalGroup.inv_def]
      congr 1
      change _ = ((route x).trans α.symm).trans (((route y).trans β.symm).symm)
      rw [← e]
      simp [reverse_trans,reverse_reverse,backward_cancel]
    change comparePaths _ _ ∈ H
    rw [eq]; exact H.mul_mem c₂ c₁
  apply top_unique
  intro g _
  obtain ⟨g⟩ := g
  induction g using Path.Homotopic.Quotient.ind with | mk p =>
  let T : Bool → Set X := fun i => if i then U else V
  have r := path_induction_open T (fun i => by cases i <;> first | exact ov | exact ou)
    (fun x => (cov x).elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)) (@R) rid (@comp)
    (fun p i => by cases i <;> first | exact hV p | exact hU p) p
  simpa [R,route,hb.1,withinPath_self,reverse_refl,comparePaths] using r

end Submission.Obl.Piccirillo__distinguishedMeridiansOfPuncturedDisk.Meridians
