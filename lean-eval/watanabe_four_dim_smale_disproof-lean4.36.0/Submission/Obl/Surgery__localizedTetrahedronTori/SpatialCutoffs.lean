import Submission.Obl.Surgery__localizedTetrahedronTori.DiskPages
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Localize the six spatial two-form corrections in the disk. Each
correction has compact support away from the diagonal, agrees with the
actual primitive near its entire page pair, and vanishes in neighborhoods
of all eleven other ordered page pairs. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.SpatialCutoffs

open Submission.Lib TetrahedronIntegral DiskPages DiskPages.Placement LinkedSpines Set Filter Topology
open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open scoped ContDiff

noncomputable section

theorem localize {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (f : X → Y) (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) :
    ∃ g : X → Y, ContDiff ℝ ∞ g ∧ tsupport g ⊆ U ∧ HasCompactSupport g ∧
      ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨v,hv,hΚv,hvU,hcv⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨w,hw,hΚw,hwv,_⟩ := exists_open_between_and_isCompact_closure hK hv hΚv
  obtain ⟨χ,hχ,_,hχv,hχw⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hv isClosed_closure hwv
  let g (x : X) := χ x • f x
  have hsub : Function.support g ⊆ Function.support χ := by
    intro x hx h
    exact hx (by change χ x • f x = 0; rw [h,zero_smul])
  have hts : tsupport g ⊆ closure v := by simpa only [tsupport,hχv] using closure_mono hsub
  refine ⟨g,contDiff_iff_contDiffAt.mpr (fun x ↦ ?_),hts.trans hvU,
    hcv.of_isClosed_subset isClosed_closure hts,fun x hx ↦ ?_⟩
  · by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hf x hx)
    · apply (contDiffAt_const (c := (0:Y))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (fun h ↦ hx (hvU h))] with z hz
      exact image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hts h))
  · filter_upwards [hw.mem_nhds (hΚw hx)] with z hz
    change χ z • f z = f z
    rw [(hχw z).mp (subset_closure hz),one_smul]

abbrev Pair := E × E

def withinDisk : Set Pair := {p | p.1 ≠ p.2 ∧ ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}

theorem isOpen_withinDisk : IsOpen withinDisk :=
  (isOpen_ne_fun continuous_fst continuous_snd).inter
    ((isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const))

theorem within_swap (p : Pair) : p.swap ∈ withinDisk ↔ p ∈ withinDisk :=
  ⟨fun h ↦ ⟨h.1.symm,h.2.2,h.2.1⟩,fun h ↦ ⟨h.1.symm,h.2.2,h.2.1⟩⟩

variable {R : Fin 4 → ℝ} {r : Fin 4 → Fin 3 → ℝ} (P : Placement R r)

def box (l : Leaf) : Set Pair := P.room (owner l) ×ˢ P.room (owner (other l))

theorem compact_box (l : Leaf) : IsCompact (box P l) := (P.compact_room _).prod (P.compact_room _)

theorem incidences : ∀ l m : Leaf, owner l = owner m → owner (other l) = owner (other m) → l = m := by decide
theorem different : ∀ l : Leaf, owner l ≠ owner (other l) := by decide

theorem boxes_disjoint {l m : Leaf} (hm : l ≠ m) : Disjoint (box P l) (box P m) := by
  apply Set.disjoint_prod.mpr
  by_cases h : owner l = owner m
  · exact Or.inr (P.rooms_disjoint _ _ (fun h' ↦ hm (incidences l m h h')))
  · exact Or.inl (P.rooms_disjoint _ _ h)

theorem box_in_disk (l : Leaf) : box P l ⊆ withinDisk := by
  intro p hp
  refine ⟨fun he ↦ Set.disjoint_left.mp (P.rooms_disjoint _ _ (different l)) hp.1 (he ▸ hp.2),?_,?_⟩
  · exact (P.room_bounded hp.1).trans (by norm_num)
  · exact (P.room_bounded hp.2).trans (by norm_num)

def others (e : Fin 6) := ⋃ l : {l : Leaf // l ≠ (true,e)}, box P l.val

theorem closed_others (e : Fin 6) : IsClosed (others P e) :=
  isClosed_iUnion_of_finite fun l ↦ (compact_box P l.val).isClosed

theorem box_avoids (e : Fin 6) : box P (true,e) ⊆ (others P e)ᶜ := by
  intro p hp h
  obtain ⟨l,hl⟩ := mem_iUnion.mp h
  exact Set.disjoint_left.mp (boxes_disjoint P l.property) hl hp

def extensionRegion (e : Fin 6) := P.valid e ∩ withinDisk ∩ (others P e)ᶜ

theorem exists_edge (hr : ∀ i j, 0 < r i j) (e : Fin 6) :
    ∃ A : Prism.Form Pair 2, ContDiff ℝ ∞ A ∧ tsupport A ⊆ extensionRegion P e ∧
      HasCompactSupport A ∧ ∀ p ∈ box P (true,e), A =ᶠ[𝓝 p] P.primitive e := by
  apply localize (compact_box P (true,e))
    (((P.isOpen_valid e).inter isOpen_withinDisk).inter (closed_others P e).isOpen_compl)
  · intro p hp
    exact ⟨⟨P.room_valid hr e hp.1 hp.2,box_in_disk P _ hp⟩,box_avoids P e hp⟩
  · exact fun x hx ↦ (P.identity_on_valid e hx.1.1).1

end
end Submission.Obl.Surgery__localizedTetrahedronTori.SpatialCutoffs
