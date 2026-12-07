-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, CellPairs.lean.
-- Adapted from this LOT tree, o060/x0148 at 5fd0472, CellPairs.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.CellHomology
import Submission.Lib.IsolatedRampIndex.Prism

/-! # Relative homology under cell attachments and retractions -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.CellHomology

open Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains
open Submission.Lib.ModTwoCompactSupports
open Submission.Lib.ModTwoRectangleHomology.BoxShell
open Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- All relative cycles in degree n+1 admit a filling modulo the exit set A. -/
def ExactMod (A : Set X) (n : ℕ) : Prop :=
  ∀ z : Chains X (n+1), bd X n z ∈ carried A n → ∃ b, z - bd X (n+1) b ∈ carried A (n+1)

theorem exactMod_iff {A : Set X} {n : ℕ} : ExactMod A n ↔ RelativeVanishes Aᶜ n := by
  delta ExactMod RelativeVanishes
  simp only [compl_compl,mem_relBoundaries]

theorem exactMod_pair (A : Set X) (n : ℕ) :
    ExactMod A n ↔ pairCycles univ A (n+1) ≤ pairBounds univ A (n+1) := by
  have ht : carried (univ : Set X) (n+2) = ⊤ := eq_top_iff.mpr fun _ _ _ _ _ => trivial
  have hb : pairBounds univ A (n+1) = relBoundaries Aᶜ (n+1) := by
    change (carried univ (n+2)).map (bd X (n+1)) ⊔ _ = (bd X (n+1)).range ⊔ carried Aᶜᶜ (n+1)
    rw [ht,Submodule.map_top,compl_compl]; rfl
  rw [exactMod_iff,hb]
  delta RelativeVanishes
  simp only [compl_compl]
  exact ⟨fun h z hz => h z hz.2,fun h z hz => h ⟨fun _ _ _ => trivial,hz⟩⟩

theorem exactMod_univ (n : ℕ) : ExactMod (univ : Set X) n :=
  fun _ _ => ⟨0,fun _ _ _ => trivial⟩

theorem exactMod_of_retract {A : Set X} {B : Set Y} (p : C(X,Y)) (i : C(Y,X))
    (hp : MapsTo p A B) (hi : MapsTo i B A) (H : (ContinuousMap.id X).Homotopy (i.comp p))
    (hA : ∀ t x, x ∈ A → H (t,x) ∈ A) {n : ℕ} (h : ExactMod B n) : ExactMod A n :=
  (exactMod_pair _ _).mpr (Submission.Lib.IsolatedRampIndex.Prism.exact_of_retraction p i (fun _ _ => trivial) hp (fun _ _ => trivial)
    hi H (fun _ _ _ => trivial) hA _ ((exactMod_pair _ _).mp h))

private theorem exactMod_of_homeomorph {A : Set X} {B : Set Y} (e : X ≃ₜ Y) (he : e ⁻¹' B = A)
    {n : ℕ} : ExactMod A n → ExactMod B n := by
  let p : C(Y,X) := ⟨e.symm,e.symm.continuous⟩
  let i : C(X,Y) := ⟨e,e.continuous⟩
  have h : i.comp p = ContinuousMap.id _ := ContinuousMap.ext e.apply_symm_apply
  let H := (ContinuousMap.Homotopy.refl (ContinuousMap.id Y)).cast rfl h.symm
  have hp : MapsTo p B A := by
    intro y hy
    rw [← he]
    change e (e.symm y) ∈ B
    rwa [e.apply_symm_apply]
  have hi : MapsTo i A B := fun x hx => by rwa [← he] at hx
  exact exactMod_of_retract p i hp hi H (fun _ _ hx => hx)

theorem exactMod_homeomorph {A : Set X} {B : Set Y} (e : X ≃ₜ Y) (he : e ⁻¹' B = A) (n : ℕ) :
    ExactMod A n ↔ ExactMod B n :=
  ⟨exactMod_of_homeomorph e he,exactMod_of_homeomorph e.symm (by rw [← he]; ext; simp)⟩

/-- The relative group of (X,A) vanishes if both groups in the same degree
for (X,P) and (P,A) vanish. -/
theorem exactMod_attach {A P : Set X} (ha : A ⊆ P) {n : ℕ}
    (hp : ExactMod P n) (hi : ExactMod ((Subtype.val : P → X) ⁻¹' A) n) : ExactMod A n := by
  intro z hz
  obtain ⟨b,hb⟩ := hp z (carried_mono ha _ hz)
  rw [← range_induced_subtype] at hb
  obtain ⟨c,he⟩ := hb
  have hc : bd P n c ∈ carried ((Subtype.val : P → X) ⁻¹' A) n := by
    apply (induced_carried_iff (subtypeMap P) Subtype.val_injective A _).mp
    rw [inducedChain_boundary,he,map_sub,Submission.Lib.RelativeModTwoChains.bd_bd,sub_zero]
    exact hz
  obtain ⟨u,hu⟩ := hi c hc
  refine ⟨b + inducedChain (subtypeMap P) _ u, ?_⟩
  have hmap := (induced_carried_iff (subtypeMap P) Subtype.val_injective A _).mpr hu
  rw [map_sub,inducedChain_boundary,he] at hmap
  rwa [map_add,sub_add_eq_sub_sub]

/-- Exactness one degree higher for (X,P) makes inclusion of (P,A)
injective on homology in the tested degree. -/
theorem exactMod_restrict {A P : Set X} (ha : A ⊆ P) {n : ℕ}
    (hx : ExactMod A n) (hp : ExactMod P (n+1)) :
    ExactMod ((Subtype.val : P → X) ⁻¹' A) n := by
  intro z hz
  let i := subtypeMap P
  have hb : bd X n (inducedChain i (n+1) z) ∈ carried A n := by
    rw [← inducedChain_boundary]
    exact (induced_carried_iff i Subtype.val_injective A _).mpr hz
  obtain ⟨c,hc⟩ := hx _ hb
  have hi : inducedChain i (n+1) z ∈ carried P (n+1) := by
    rw [← range_induced_subtype]
    exact ⟨_,rfl⟩
  have hd := (carried P (n+1)).sub_mem hi (carried_mono ha _ hc)
  rw [sub_sub_cancel] at hd
  obtain ⟨u,hu⟩ := hp c hd
  rw [← range_induced_subtype] at hu
  obtain ⟨v,he⟩ := hu
  refine ⟨v,(induced_carried_iff i Subtype.val_injective A _).mp ?_⟩
  rw [map_sub,inducedChain_boundary,show inducedChain i _ v = _ from he,map_sub,
    Submission.Lib.RelativeModTwoChains.bd_bd,sub_zero]
  exact hc

/-- If every relative cycle of (X,A) fills and the preceding degree of
(P,A) vanishes, the same degree of (X,P) must vanish. -/
theorem exactMod_quotient {A P : Set X} (ha : A ⊆ P) {n : ℕ}
    (hx : ExactMod A (n+1)) (hp : ExactMod ((Subtype.val : P → X) ⁻¹' A) n) :
    ExactMod P (n+1) := by
  intro z hz
  rw [← range_induced_subtype] at hz
  obtain ⟨w,hw⟩ := hz
  let i := subtypeMap P
  have hw' : bd P n w = 0 := induced_subtype_injective P n (by
    rw [inducedChain_boundary,hw,Submission.Lib.RelativeModTwoChains.bd_bd,map_zero])
  obtain ⟨b,hb⟩ := hp w (hw' ▸ Submodule.zero_mem _)
  have he := (induced_carried_iff i Subtype.val_injective A _).mpr hb
  rw [map_sub,show inducedChain i _ w = _ from hw,inducedChain_boundary,← map_sub] at he
  obtain ⟨u,hu⟩ := hx _ he
  have hi : inducedChain i (n+2) b ∈ carried P (n+2) := by
    rw [← range_induced_subtype]
    exact ⟨_,rfl⟩
  refine ⟨u,?_⟩
  have h := (carried P _).add_mem (carried_mono ha _ hu) hi
  convert h using 1
  abel

/-- An absolute class remains nonzero relative to A when A has no
homology in that same degree. -/
theorem not_exactMod_of_absolute {A : Set X} {n : ℕ} (ha : Exact A n) (hx : ¬Exact X n) :
    ¬ExactMod A n := by
  intro h
  have ha' : Exact ((Aᶜ)ᶜ : Set X) n := by rw [compl_compl]; exact ha
  exact hx (exact_of_relative ha' (exactMod_iff.mp h))

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.CellHomology
