import Submission.TerminalPlaquetteGlobal
import Submission.TorusChains

open scoped BigOperators symmDiff

namespace Submission.TerminalHomology

open LeanEval.Analysis.IsingPhaseTransition
open Submission.Helpers Submission.TerminalFourier
open Submission.TerminalMatching Submission.TerminalMatchingExterior
open Submission.TerminalPlaquette Submission.TerminalPlaquetteGlobal
open Submission.TorusChains Submission.TorusSectors

variable {L : ℕ} [NeZero L]

def finDirectionBond (p : FinSite L) : Fin 4 → FinBond L
  | ⟨0, _⟩ => Sum.inl p
  | ⟨1, _⟩ => Sum.inr p
  | ⟨2, _⟩ => Sum.inl (cyclicPred L p.1, p.2)
  | ⟨3, _⟩ => Sum.inr (p.1, cyclicPred L p.2)

def pulledChain
    (A : Finset (IsingBond L)) : FinChain L :=
  fun e => if finBondEquiv L e ∈ A then 1 else 0

def deltaFace (p : FinSite L) : FinSite L → Bit :=
  fun q => if q = p then 1 else 0

def finFaceLatticeBond (p : FinSite L) : Fin 4 → FinBond L
  | ⟨0, _⟩ => Sum.inl p
  | ⟨1, _⟩ => Sum.inr (cyclicSucc L p.1, p.2)
  | ⟨2, _⟩ => Sum.inl (p.1, cyclicSucc L p.2)
  | ⟨3, _⟩ => Sum.inr p

def finFaceBondSet (p : FinSite L) : Finset (FinBond L) :=
  {finFaceLatticeBond p 0, finFaceLatticeBond p 1,
    finFaceLatticeBond p 2, finFaceLatticeBond p 3}

noncomputable def selectedFaceList
    (c : FinSite L → Bit) : List (FinSite L) :=
  ((Finset.univ : Finset (FinSite L)).filter fun p => c p ≠ 0).toList

def toggleFaceList :
    List (FinSite L) →
      Finset (IsingBond L) → Finset (IsingBond L)
  | [], A => A
  | p :: ps, A =>
      toggleFaceList ps
        (A ∆ faceBondSet (finSiteEquiv L p))

@[simp]
theorem finBondEquiv_finDirectionBond
    (p : FinSite L) (d : Fin 4) :
    finBondEquiv L (finDirectionBond p d) =
      directionBond (finSiteEquiv L p) d := by
  fin_cases d
  · rfl
  · rfl
  · simp [finDirectionBond, finBondEquiv, directionBond,
      finSiteEquiv_left]
  · simp [finDirectionBond, finBondEquiv, directionBond,
      finSiteEquiv_down]

theorem pulledChain_finDirectionBond
    (A : Finset (IsingBond L)) (p : FinSite L) (d : Fin 4) :
    pulledChain A (finDirectionBond p d) =
      ((directionSelected A (finSiteEquiv L p) d).toNat : Bit) := by
  rw [pulledChain, directionSelected,
    finBondEquiv_finDirectionBond]
  by_cases h : directionBond (finSiteEquiv L p) d ∈ A <;>
    simp [h]

theorem isCycle_pulledChain_iff
    (A : Finset (IsingBond L)) :
    IsCycle (pulledChain A) ↔ IsEvenSubgraph A := by
  constructor
  · intro hcycle p
    obtain ⟨q, rfl⟩ := (finSiteEquiv L).surjective p
    have hc := hcycle q
    have hcount :=
      incidenceCount_eq_directionSelected A (finSiteEquiv L q)
    rw [hcount]
    simp only [IsCycle, horizontalPart, verticalPart] at hc
    change
      pulledChain A (finDirectionBond q 0) +
          pulledChain A (finDirectionBond q 1) +
          pulledChain A (finDirectionBond q 2) +
          pulledChain A (finDirectionBond q 3) = 0 at hc
    simp_rw [pulledChain_finDirectionBond] at hc
    apply ZMod.natCast_eq_zero_iff_even.mp
    simpa [Nat.cast_add] using hc
  · intro hA p
    have heven := hA (finSiteEquiv L p)
    rw [incidenceCount_eq_directionSelected] at heven
    simp only [IsCycle, horizontalPart, verticalPart]
    change
      pulledChain A (finDirectionBond p 0) +
          pulledChain A (finDirectionBond p 1) +
          pulledChain A (finDirectionBond p 2) +
          pulledChain A (finDirectionBond p 3) = 0
    simp_rw [pulledChain_finDirectionBond]
    apply ZMod.natCast_eq_zero_iff_even.mpr at heven
    simpa [Nat.cast_add] using heven

theorem pulledChain_symmDiff
    (A B : Finset (IsingBond L)) :
    pulledChain (A ∆ B) = pulledChain A + pulledChain B := by
  funext e
  by_cases hA : finBondEquiv L e ∈ A <;>
    by_cases hB : finBondEquiv L e ∈ B <;>
      simp [pulledChain, Finset.mem_symmDiff, hA, hB,
        CharTwo.add_self_eq_zero]

theorem isEvenSubgraph_symmDiff
    {A B : Finset (IsingBond L)}
    (hA : IsEvenSubgraph A) (hB : IsEvenSubgraph B) :
    IsEvenSubgraph (A ∆ B) := by
  rw [← isCycle_pulledChain_iff] at hA hB ⊢
  rw [pulledChain_symmDiff]
  intro p
  have ha := hA p
  have hb := hB p
  simp only [IsCycle, horizontalPart, verticalPart,
    Pi.add_apply] at ha hb ⊢
  linear_combination ha + hb

@[simp]
theorem finBondEquiv_finFaceLatticeBond
    (p : FinSite L) (e : Fin 4) :
    finBondEquiv L (finFaceLatticeBond p e) =
      faceLatticeBond (finSiteEquiv L p) e := by
  fin_cases e
  · rfl
  · simp [finFaceLatticeBond, finBondEquiv,
      faceLatticeBond, finSiteEquiv_right]
  · simp [finFaceLatticeBond, finBondEquiv,
      faceLatticeBond, finSiteEquiv_up]
  · rfl

theorem finBondEquiv_mem_faceBondSet_iff
    (p : FinSite L) (e : FinBond L) :
    finBondEquiv L e ∈ faceBondSet (finSiteEquiv L p) ↔
      e ∈ finFaceBondSet p := by
  rw [faceBondSet_eq_image]
  constructor
  · rw [Finset.mem_image]
    rintro ⟨k, _, hk⟩
    rw [← finBondEquiv_finFaceLatticeBond] at hk
    have he := (finBondEquiv L).injective hk
    subst e
    fin_cases k <;>
      simp [finFaceBondSet]
  · intro he
    simp only [finFaceBondSet, Finset.mem_insert,
      Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      rw [finBondEquiv_finFaceLatticeBond] <;>
      exact Finset.mem_image.mpr
        ⟨_, Finset.mem_univ _, rfl⟩

theorem pulledChain_faceBondSet
    (p : FinSite L) :
    pulledChain (faceBondSet (finSiteEquiv L p)) =
      finsetChain (finFaceBondSet p) := by
  funext e
  simp only [pulledChain, finsetChain_apply,
    finBondEquiv_mem_faceBondSet_iff]

theorem cyclicPred_cyclicSucc
    (x : Fin L) :
    cyclicPred L (cyclicSucc L x) = x := by
  apply Fin.ext
  simp [cyclicPred, cyclicSucc]

theorem cyclicPred_ne_self
    (hL : 3 ≤ L) (x : Fin L) :
    cyclicPred L x ≠ x := by
  letI : Nontrivial (ZMod L) :=
    ZMod.nontrivial_iff.mpr (by omega)
  intro h
  have hz := congrArg (ZMod.finEquiv L) h
  simp [cyclicPred] at hz

theorem cyclicSucc_ne_self
    (hL : 3 ≤ L) (x : Fin L) :
    cyclicSucc L x ≠ x := by
  intro h
  apply cyclicPred_ne_self hL x
  calc
    cyclicPred L x = cyclicPred L (cyclicSucc L x) :=
      (congrArg (cyclicPred L) h).symm
    _ = x := cyclicPred_cyclicSucc x

theorem finsetChain_finFaceBondSet
    (p : FinSite L) (hL : 3 ≤ L) :
    finsetChain (finFaceBondSet p) =
      faceBoundary (deltaFace p) := by
  funext e
  cases e with
  | inl q =>
      have hdistinct :
          (p.1, cyclicSucc L p.2) ≠ p := by
        intro h
        exact cyclicSucc_ne_self hL p.2 (congrArg Prod.snd h)
      have hpredDistinct :
          (p.1, cyclicPred L p.2) ≠ p := by
        intro h
        exact cyclicPred_ne_self hL p.2 (congrArg Prod.snd h)
      have hadj :
          (q.1, cyclicPred L q.2) = p ↔
            q = (p.1, cyclicSucc L p.2) := by
        constructor
        · intro h
          have hx := congrArg (fun r : FinSite L => r.1) h
          have hy := congrArg (fun r : FinSite L => r.2) h
          exact Prod.ext hx
            (calc
              q.2 = cyclicSucc L (cyclicPred L q.2) :=
                (cyclicSucc_cyclicPred L q.2).symm
              _ = cyclicSucc L p.2 :=
                congrArg (cyclicSucc L) hy)
        · rintro rfl
          simp [cyclicPred_cyclicSucc]
      by_cases hq : q = p <;>
        by_cases htop : q = (p.1, cyclicSucc L p.2) <;>
          simp [finsetChain, finFaceBondSet, finFaceLatticeBond,
            faceBoundary, deltaFace, hq, htop, hadj,
            hdistinct, hpredDistinct, cyclicPred_cyclicSucc]
  | inr q =>
      have hdistinct :
          (cyclicSucc L p.1, p.2) ≠ p := by
        intro h
        exact cyclicSucc_ne_self hL p.1 (congrArg Prod.fst h)
      have hpredDistinct :
          (cyclicPred L p.1, p.2) ≠ p := by
        intro h
        exact cyclicPred_ne_self hL p.1 (congrArg Prod.fst h)
      have hadj :
          (cyclicPred L q.1, q.2) = p ↔
            q = (cyclicSucc L p.1, p.2) := by
        constructor
        · intro h
          have hx := congrArg (fun r : FinSite L => r.1) h
          have hy := congrArg (fun r : FinSite L => r.2) h
          exact Prod.ext
            (calc
              q.1 = cyclicSucc L (cyclicPred L q.1) :=
                (cyclicSucc_cyclicPred L q.1).symm
              _ = cyclicSucc L p.1 :=
                congrArg (cyclicSucc L) hx)
            hy
        · rintro rfl
          simp [cyclicPred_cyclicSucc]
      by_cases hq : q = p <;>
        by_cases hright : q = (cyclicSucc L p.1, p.2) <;>
          simp [finsetChain, finFaceBondSet, finFaceLatticeBond,
            faceBoundary, deltaFace, hq, hright, hadj,
            hdistinct, hpredDistinct, cyclicPred_cyclicSucc]

theorem pulledChain_faceBondSet_eq_boundary
    (p : FinSite L) (hL : 3 ≤ L) :
    pulledChain (faceBondSet (finSiteEquiv L p)) =
      faceBoundary (deltaFace p) := by
  rw [pulledChain_faceBondSet, finsetChain_finFaceBondSet p hL]

theorem isCycle_faceBoundary
    (c : FinSite L → Bit) :
    IsCycle (faceBoundary c) := by
  intro p
  simp only [IsCycle, horizontalPart, verticalPart, faceBoundary]
  have hself (a : Bit) : a + a = 0 := by
    exact CharTwo.add_self_eq_zero a
  have htwo : (2 : Bit) = 0 := by
    change (1 : Bit) + 1 = 0
    exact CharTwo.add_self_eq_zero 1
  abel_nf
  simp [htwo]

theorem faceBondSet_even
    (p : FinSite L) (hL : 3 ≤ L) :
    IsEvenSubgraph (faceBondSet (finSiteEquiv L p)) := by
  rw [← isCycle_pulledChain_iff,
    pulledChain_faceBondSet_eq_boundary p hL]
  exact isCycle_faceBoundary (deltaFace p)

theorem toggleFaceList_even
    (ps : List (FinSite L))
    {A : Finset (IsingBond L)} (hA : IsEvenSubgraph A)
    (hL : 3 ≤ L) :
    IsEvenSubgraph (toggleFaceList ps A) := by
  induction ps generalizing A with
  | nil => exact hA
  | cons p ps ih =>
      exact ih
        (isEvenSubgraph_symmDiff hA (faceBondSet_even p hL))

theorem matchingCoefficient_toggleFaceList
    (ps : List (FinSite L))
    {A : Finset (IsingBond L)} (hA : IsEvenSubgraph A)
    (hL : 3 ≤ L) :
    matchingCoefficient (toggleFaceList ps A) =
      matchingCoefficient A := by
  induction ps generalizing A with
  | nil => rfl
  | cons p ps ih =>
      calc
        matchingCoefficient
            (toggleFaceList ps
              (A ∆ faceBondSet (finSiteEquiv L p))) =
          matchingCoefficient
            (A ∆ faceBondSet (finSiteEquiv L p)) :=
          ih (isEvenSubgraph_symmDiff hA
            (faceBondSet_even p hL))
        _ = matchingCoefficient A :=
          (matchingCoefficient_toggle_face A hA
            (finSiteEquiv L p) hL).symm

theorem pulledChain_toggleFaceList
    (ps : List (FinSite L))
    (A : Finset (IsingBond L)) (hL : 3 ≤ L) :
    pulledChain (toggleFaceList ps A) =
      pulledChain A +
        (ps.map fun p => faceBoundary (deltaFace p)).sum := by
  induction ps generalizing A with
  | nil => simp [toggleFaceList]
  | cons p ps ih =>
      rw [toggleFaceList, ih]
      rw [pulledChain_symmDiff,
        pulledChain_faceBondSet_eq_boundary p hL]
      simp only [List.map_cons, List.sum_cons]
      abel

theorem selectedFaceList_nodup
    (c : FinSite L → Bit) :
    (selectedFaceList c).Nodup :=
  Finset.nodup_toList _

@[simp]
theorem selectedFaceList_toFinset
    (c : FinSite L → Bit) :
    (selectedFaceList c).toFinset =
      (Finset.univ : Finset (FinSite L)).filter fun p => c p ≠ 0 := by
  simp [selectedFaceList]

theorem bit_eq_one_of_ne_zero
    {x : Bit} (hx : x ≠ 0) :
    x = 1 := by
  apply ZMod.val_injective 2
  have hxlt := ZMod.val_lt x
  have hxval : x.val ≠ 0 := by
    intro hzero
    apply hx
    apply ZMod.val_injective 2
    simpa [hzero]
  have hxone : x.val = 1 := by omega
  exact hxone.trans (ZMod.val_one 2).symm

theorem sum_deltaFace_selectedFaceList
    (c : FinSite L → Bit) :
    ((selectedFaceList c).map deltaFace).sum = c := by
  funext q
  have heval (ps : List (FinSite L)) :
      ((ps.map deltaFace).sum) q =
        (ps.map fun p => if q = p then (1 : Bit) else 0).sum := by
    induction ps with
    | nil => simp
    | cons p ps ih => simp [deltaFace, ih, eq_comm]
  rw [heval]
  rw [← List.sum_toFinset _ (selectedFaceList_nodup c),
    selectedFaceList_toFinset]
  by_cases hq : c q = 0
  · simp [hq]
  · have hq1 : c q = 1 := bit_eq_one_of_ne_zero hq
    simp [hq, hq1]

theorem faceBoundary_add
    (c d : FinSite L → Bit) :
    faceBoundary (c + d) = faceBoundary c + faceBoundary d := by
  funext e
  cases e <;>
    simp only [faceBoundary, Pi.add_apply] <;>
    abel

theorem faceBoundary_list_sum
    (cs : List (FinSite L → Bit)) :
    faceBoundary cs.sum =
      (cs.map faceBoundary).sum := by
  induction cs with
  | nil =>
      funext e
      cases e <;> simp [faceBoundary]
  | cons c cs ih =>
      rw [List.sum_cons, List.map_cons, List.sum_cons,
        faceBoundary_add, ih]

theorem sum_selectedFaceBoundaries
    (c : FinSite L → Bit) :
    ((selectedFaceList c).map fun p =>
        faceBoundary (deltaFace p)).sum =
      faceBoundary c := by
  calc
    ((selectedFaceList c).map fun p =>
        faceBoundary (deltaFace p)).sum =
      faceBoundary (((selectedFaceList c).map deltaFace).sum) :=
      by
        simpa [Function.comp_def] using
          (faceBoundary_list_sum
            ((selectedFaceList c).map deltaFace)).symm
    _ = faceBoundary c :=
      congrArg faceBoundary (sum_deltaFace_selectedFaceList c)

theorem pulledChain_toggleSelectedFaces
    (c : FinSite L → Bit)
    (A : Finset (IsingBond L)) (hL : 3 ≤ L) :
    pulledChain
        (toggleFaceList (selectedFaceList c) A) =
      pulledChain A + faceBoundary c := by
  rw [pulledChain_toggleFaceList (selectedFaceList c) A hL,
    sum_selectedFaceBoundaries]

def homologyRepresentative
    (z : FinChain L) : FinChain L :=
  fun e =>
    horizontalWinding z * horizontalLoop e +
      verticalWinding z * verticalLoop e

def bondSetOfChain
    (z : FinChain L) : Finset (IsingBond L) :=
  ((Finset.univ : Finset (FinBond L)).filter fun e => z e ≠ 0).map
    (finBondEquiv L).toEmbedding

theorem pulledChain_bondSetOfChain
    (z : FinChain L) :
    pulledChain (bondSetOfChain z) = z := by
  funext e
  by_cases he : z e = 0
  · simp [pulledChain, bondSetOfChain, he]
  · have he1 : z e = 1 := bit_eq_one_of_ne_zero he
    simp [pulledChain, bondSetOfChain, he, he1]

theorem pulledChain_injective :
    Function.Injective
      (pulledChain (L := L)) := by
  intro A B h
  ext e
  obtain ⟨f, rfl⟩ := (finBondEquiv L).surjective e
  have hf := congrFun h f
  by_cases hA : finBondEquiv L f ∈ A <;>
    by_cases hB : finBondEquiv L f ∈ B <;>
      simp [pulledChain, hA, hB] at hf ⊢

theorem isCycle_add
    {z w : FinChain L}
    (hz : IsCycle z) (hw : IsCycle w) :
    IsCycle (z + w) := by
  intro p
  have hz' := hz p
  have hw' := hw p
  simp only [IsCycle, horizontalPart, verticalPart,
    Pi.add_apply] at hz' hw' ⊢
  linear_combination hz' + hw'

theorem isCycle_homologyRepresentative
    (z : FinChain L) :
    IsCycle (homologyRepresentative z) := by
  intro p
  simp only [IsCycle, horizontalPart, verticalPart,
    homologyRepresentative, horizontalLoop, verticalLoop]
  have hself (x : Bit) : x + x = 0 := by
    exact CharTwo.add_self_eq_zero x
  by_cases hx : p.2 = 0 <;>
    by_cases hy : p.1 = 0 <;>
      simp [hx, hy, hself]
  all_goals
    simpa [add_assoc] using
      CharTwo.add_self_eq_zero
        (horizontalWinding z + verticalWinding z)

theorem even_bondSetOf_homologyRepresentative
    {A : Finset (IsingBond L)} (hA : IsEvenSubgraph A) :
    IsEvenSubgraph
      (bondSetOfChain (homologyRepresentative (pulledChain A))) := by
  rw [← isCycle_pulledChain_iff,
    pulledChain_bondSetOfChain]
  exact isCycle_homologyRepresentative (pulledChain A)

theorem toggle_representative_eq
    {A : Finset (IsingBond L)} (hA : IsEvenSubgraph A)
    (hL : 3 ≤ L) :
    toggleFaceList
        (selectedFaceList (facePotential (pulledChain A)))
        (bondSetOfChain
          (homologyRepresentative (pulledChain A))) =
      A := by
  apply pulledChain_injective
  rw [pulledChain_toggleSelectedFaces _ _ hL,
    pulledChain_bondSetOfChain]
  have hdecomp :=
    cycle_decomposition ((isCycle_pulledChain_iff A).mpr hA)
  funext e
  have he := congrFun hdecomp e
  rw [he]
  simp only [Pi.add_apply, homologyRepresentative]
  abel

theorem matchingCoefficient_eq_homologyRepresentative
    {A : Finset (IsingBond L)} (hA : IsEvenSubgraph A)
    (hL : 3 ≤ L) :
    matchingCoefficient A =
      matchingCoefficient
        (bondSetOfChain
          (homologyRepresentative (pulledChain A))) := by
  let R :=
    bondSetOfChain (homologyRepresentative (pulledChain A))
  have hR : IsEvenSubgraph R :=
    even_bondSetOf_homologyRepresentative hA
  have htoggle :=
    matchingCoefficient_toggleFaceList
      (selectedFaceList (facePotential (pulledChain A)))
      hR hL
  rw [toggle_representative_eq hA hL] at htoggle
  exact htoggle

theorem matchingCoefficient_eq_of_windings_eq
    {A B : Finset (IsingBond L)}
    (hA : IsEvenSubgraph A) (hB : IsEvenSubgraph B)
    (hh :
      horizontalWinding (pulledChain A) =
        horizontalWinding (pulledChain B))
    (hv :
      verticalWinding (pulledChain A) =
        verticalWinding (pulledChain B))
    (hL : 3 ≤ L) :
    matchingCoefficient A = matchingCoefficient B := by
  rw [matchingCoefficient_eq_homologyRepresentative hA hL,
    matchingCoefficient_eq_homologyRepresentative hB hL]
  have hrep :
      homologyRepresentative (pulledChain A) =
        homologyRepresentative (pulledChain B) := by
    funext e
    simp [homologyRepresentative, hh, hv]
  rw [hrep]

def pulledBondSet
    (A : Finset (IsingBond L)) : Finset (FinBond L) :=
  (Finset.univ : Finset (FinBond L)).filter fun e =>
    finBondEquiv L e ∈ A

theorem pulledChain_eq_finsetChain
    (A : Finset (IsingBond L)) :
    pulledChain A = finsetChain (pulledBondSet A) := by
  funext e
  simp [pulledChain, pulledBondSet, finsetChain]

theorem horizontalWinding_finsetChain
    (B : Finset (FinBond L)) :
    horizontalWinding (finsetChain B) =
      ((B.filter finCrossesHorizontalSeam).card : Bit) := by
  let Y : Finset (Fin L) :=
    (Finset.univ : Finset (Fin L)).filter fun y =>
      Sum.inl (lastFin L, y) ∈ B
  have hcard :
      Y.card =
        (B.filter finCrossesHorizontalSeam).card := by
    apply Finset.card_bij
        (fun y _ => (Sum.inl (lastFin L, y) : FinBond L))
    · intro y hy
      simp only [Y, Finset.mem_filter, Finset.mem_univ,
        true_and] at hy
      exact Finset.mem_filter.mpr
        ⟨hy, by simp [finCrossesHorizontalSeam]⟩
    · intro y₁ hy₁ y₂ hy₂ h
      simpa using h
    · intro e he
      simp only [Finset.mem_filter] at he
      rcases he with ⟨heB, heSeam⟩
      cases e with
      | inl p =>
          rcases p with ⟨x, y⟩
          simp only [finCrossesHorizontalSeam] at heSeam
          subst x
          refine ⟨y, ?_, ?_⟩
          · simpa [Y] using heB
          · rfl
      | inr p =>
          simp [finCrossesHorizontalSeam] at heSeam
  calc
    horizontalWinding (finsetChain B) =
        ∑ y : Fin L,
          if Sum.inl (lastFin L, y) ∈ B then 1 else 0 := by
      rfl
    _ = (Y.card : Bit) := by
      simp [Y]
    _ = ((B.filter finCrossesHorizontalSeam).card : Bit) := by
      rw [hcard]

theorem verticalWinding_finsetChain
    (B : Finset (FinBond L)) :
    verticalWinding (finsetChain B) =
      ((B.filter finCrossesVerticalSeam).card : Bit) := by
  let X : Finset (Fin L) :=
    (Finset.univ : Finset (Fin L)).filter fun x =>
      Sum.inr (x, lastFin L) ∈ B
  have hcard :
      X.card =
        (B.filter finCrossesVerticalSeam).card := by
    apply Finset.card_bij
        (fun x _ => (Sum.inr (x, lastFin L) : FinBond L))
    · intro x hx
      simp only [X, Finset.mem_filter, Finset.mem_univ,
        true_and] at hx
      exact Finset.mem_filter.mpr
        ⟨hx, by simp [finCrossesVerticalSeam]⟩
    · intro x₁ hx₁ x₂ hx₂ h
      simpa using h
    · intro e he
      simp only [Finset.mem_filter] at he
      rcases he with ⟨heB, heSeam⟩
      cases e with
      | inl p =>
          simp [finCrossesVerticalSeam] at heSeam
      | inr p =>
          rcases p with ⟨x, y⟩
          simp only [finCrossesVerticalSeam] at heSeam
          subst y
          refine ⟨x, ?_, ?_⟩
          · simpa [X] using heB
          · rfl
  calc
    verticalWinding (finsetChain B) =
        ∑ x : Fin L,
          if Sum.inr (x, lastFin L) ∈ B then 1 else 0 := by
      rfl
    _ = (X.card : Bit) := by
      simp [X]
    _ = ((B.filter finCrossesVerticalSeam).card : Bit) := by
      rw [hcard]

theorem card_pulled_horizontalSeam
    (A : Finset (IsingBond L)) :
    ((pulledBondSet A).filter finCrossesHorizontalSeam).card =
      (A.filter crossesHorizontalSeam).card := by
  apply Finset.card_bij
      (fun e _ => finBondEquiv L e)
  · intro e he
    simp only [Finset.mem_filter, pulledBondSet,
      Finset.mem_univ, true_and] at he
    exact Finset.mem_filter.mpr
      ⟨he.1,
        (crossesHorizontalSeam_finBondEquiv L e).mpr he.2⟩
  · intro e₁ he₁ e₂ he₂ h
    exact (finBondEquiv L).injective h
  · intro e he
    simp only [Finset.mem_filter] at he
    rcases he with ⟨heA, heSeam⟩
    obtain ⟨f, rfl⟩ := (finBondEquiv L).surjective e
    exact ⟨f, by
      simp [pulledBondSet, heA,
        (crossesHorizontalSeam_finBondEquiv L f).mp heSeam],
      rfl⟩

theorem card_pulled_verticalSeam
    (A : Finset (IsingBond L)) :
    ((pulledBondSet A).filter finCrossesVerticalSeam).card =
      (A.filter crossesVerticalSeam).card := by
  apply Finset.card_bij
      (fun e _ => finBondEquiv L e)
  · intro e he
    simp only [Finset.mem_filter, pulledBondSet,
      Finset.mem_univ, true_and] at he
    exact Finset.mem_filter.mpr
      ⟨he.1,
        (crossesVerticalSeam_finBondEquiv L e).mpr he.2⟩
  · intro e₁ he₁ e₂ he₂ h
    exact (finBondEquiv L).injective h
  · intro e he
    simp only [Finset.mem_filter] at he
    rcases he with ⟨heA, heSeam⟩
    obtain ⟨f, rfl⟩ := (finBondEquiv L).surjective e
    exact ⟨f, by
      simp [pulledBondSet, heA,
        (crossesVerticalSeam_finBondEquiv L f).mp heSeam],
      rfl⟩

def sectorBit (a : Fin 2) : Bit :=
  ZMod.finEquiv 2 a

theorem sectorBit_parityFin (n : ℕ) :
    sectorBit (parityFin n) = (n : Bit) := by
  apply ZMod.val_injective 2
  change (parityFin n).val = ZMod.val (n : Bit)
  simp [parityFin, ZMod.val_natCast]

theorem horizontalWinding_pulledChain
    (A : Finset (IsingBond L)) :
    horizontalWinding (pulledChain A) =
      sectorBit (horizontalParity A) := by
  rw [pulledChain_eq_finsetChain,
    horizontalWinding_finsetChain,
    card_pulled_horizontalSeam,
    horizontalParity, sectorBit_parityFin]

theorem verticalWinding_pulledChain
    (A : Finset (IsingBond L)) :
    verticalWinding (pulledChain A) =
      sectorBit (verticalParity A) := by
  rw [pulledChain_eq_finsetChain,
    verticalWinding_finsetChain,
    card_pulled_verticalSeam,
    verticalParity, sectorBit_parityFin]

theorem matchingCoefficient_eq_of_sector_eq
    {A B : Finset (IsingBond L)}
    (hA : IsEvenSubgraph A) (hB : IsEvenSubgraph B)
    (hh : horizontalParity A = horizontalParity B)
    (hv : verticalParity A = verticalParity B)
    (hL : 3 ≤ L) :
    matchingCoefficient A = matchingCoefficient B := by
  apply matchingCoefficient_eq_of_windings_eq hA hB
  · rw [horizontalWinding_pulledChain,
      horizontalWinding_pulledChain, hh]
  · rw [verticalWinding_pulledChain,
      verticalWinding_pulledChain, hv]
  · exact hL

end Submission.TerminalHomology
