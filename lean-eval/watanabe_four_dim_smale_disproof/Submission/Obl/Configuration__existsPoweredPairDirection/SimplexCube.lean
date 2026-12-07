import Submission.Obl.Configuration__existsPoweredPairDirection.CubeFaces

open Convexity Finset Set Topology
open scoped unitInterval

namespace Submission.Obl.Configuration__existsPoweredPairDirection

noncomputable section

abbrev Delta (n : ℕ) := StdSimplex ℝ (Fin (n+1))

def mkDelta {n : ℕ} (w : Fin (n+1) → ℝ) (h : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    Delta n :=
  ⟨Finsupp.equivFunOnFinite.symm w, h, by rw [Finsupp.sum_fintype _ _ (by simp)]; exact hs⟩

def border (n : ℕ) : Set (Delta n) := {p | ∃ i, p.weights i = 0}

def faceIn {n : ℕ} (i : Fin (n+2)) : C(Delta n, Delta (n+1)) :=
  ⟨StdSimplex.map i.succAbove, by fun_prop⟩

theorem faceIn_range {n : ℕ} (i : Fin (n+2)) (p : Delta (n+1)) :
    p ∈ Set.range (faceIn i) ↔ p.weights i = 0 := by
  change p ∈ Set.range (StdSimplex.map i.succAbove) ↔ _
  rw [StdSimplex.mem_range_map_iff,Fin.range_succAbove]
  simp

theorem faceIn_border {n : ℕ} (i : Fin (n+2)) (p : Delta n) : faceIn i p ∈ border _ :=
  ⟨i, (faceIn_range i _).mp ⟨p,rfl⟩⟩

def maxWeight {n : ℕ} (p : Delta n) := univ.sup' univ_nonempty p.weights

theorem le_maxWeight {n : ℕ} (p : Delta n) (i : Fin (n+1)) : p.weights i ≤ maxWeight p :=
  Finset.le_sup' (fun i ↦ p.weights i) (mem_univ i)

theorem maxWeight_pos {n : ℕ} (p : Delta n) : 0 < maxWeight p := by
  by_contra! h
  have h0 (i : Fin (n+1)) : p.weights i = 0 :=
    le_antisymm ((le_maxWeight p i).trans h) (p.weights_nonneg i)
  have := p.total_of_fintype
  simp [h0] at this

theorem continuous_maxWeight (n : ℕ) : Continuous (maxWeight (n := n)) := by
  rw [show maxWeight (n := n) = Finset.univ.sup' Finset.univ_nonempty (fun i (p : Delta n) ↦ p.weights i) by
    funext p; rw [Finset.sup'_apply]; rfl]
  exact
    (Continuous.finset_sup' (f := fun i (p : Delta n) ↦ p.weights i) univ_nonempty
      (fun i _ ↦ StdSimplex.continuous_weights_apply ℝ i))

/-- Embed the simplex as the union of the upper facets of the cube. -/
def toUpper (n : ℕ) : C(Delta n, Box (Fin (n+1))) where
  toFun p i := ⟨p.weights i / maxWeight p, div_nonneg (p.weights_nonneg i) (maxWeight_pos p).le,
    (div_le_one (maxWeight_pos p)).mpr (le_maxWeight p i)⟩
  continuous_toFun := continuous_pi fun i ↦ Continuous.subtype_mk
    ((StdSimplex.continuous_weights_apply ℝ i).div (continuous_maxWeight n)
      (fun p ↦ (maxWeight_pos p).ne')) _

theorem toUpper_hits {n : ℕ} (p : Delta n) : ∃ j, toUpper n p j = 1 := by
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' univ_nonempty (fun i ↦ p.weights i)
  exact ⟨j, Subtype.ext (show p.weights j / maxWeight p = 1 by
    rw [← show maxWeight p = p.weights j from hj, div_self (maxWeight_pos p).ne'])⟩

def cubeMass {n : ℕ} (u : Box (Fin (n+1))) : ℝ := ∑ i, (u i : ℝ)

theorem upper_mass {n : ℕ} (u : Box (Fin (n+1))) {j} (h : u j = 1) : 1 ≤ cubeMass u := by
  have hj := Finset.single_le_sum (f := fun i ↦ (u i : ℝ)) (fun i _ ↦ (u i).2.1) (mem_univ j)
  simpa [h,cubeMass] using hj

def extraMass {n : ℕ} (u : Box (Fin (n+1))) := max 1 (cubeMass u) - cubeMass u

/-- Extend normalization on the upper facets to the whole cube by adding missing mass
to vertex zero before dividing. -/
def fromCube (n : ℕ) : C(Box (Fin (n+1)), Delta n) where
  toFun u := mkDelta (fun i ↦ ((u i : ℝ) + if i = 0 then extraMass u else 0) / max 1 (cubeMass u))
    (fun i ↦ div_nonneg (add_nonneg (u i).2.1 (by
      split <;> simp [extraMass])) (le_trans zero_le_one (le_max_left _ _))) (by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      change (cubeMass u + (max 1 (cubeMass u) - cubeMass u)) / _ = _
      rw [add_sub_cancel, div_self (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'])
  continuous_toFun := by
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
    apply continuous_pi
    intro i
    change Continuous fun u : Box (Fin (n+1)) ↦
      ((u i : ℝ) + if i = 0 then extraMass u else 0) / max 1 (cubeMass u)
    have hm : Continuous (cubeMass (n := n)) :=
      continuous_finsetSum _ fun j _ ↦ continuous_subtype_val.comp (continuous_apply j)
    have he : Continuous (extraMass (n := n)) := (continuous_const.max hm).sub hm
    have hi : Continuous (fun u : Box (Fin (n+1)) ↦ if i = 0 then extraMass u else 0) := by
      by_cases h : i = 0 <;> simp only [h,ite_true,ite_false]
      · exact he
      · exact continuous_const
    exact ((continuous_subtype_val.comp (continuous_apply i)).add hi).div (continuous_const.max hm)
      fun u ↦ (lt_of_lt_of_le zero_lt_one (le_max_left 1 (cubeMass u))).ne'

theorem fromCube_of_upper {n : ℕ} (u : Box (Fin (n+1))) {j} (hj : u j = 1) (i) :
    (fromCube n u).weights i = (u i : ℝ) / cubeMass u := by
  change ((u i : ℝ) + if i = 0 then extraMass u else 0) / max 1 (cubeMass u) = _
  simp [extraMass, max_eq_right (upper_mass u hj)]

theorem fromCube_toUpper {n : ℕ} (p : Delta n) : fromCube n (toUpper n p) = p := by
  obtain ⟨j,hj⟩ := toUpper_hits p
  apply StdSimplex.ext
  ext i
  rw [fromCube_of_upper _ hj]
  have hm : cubeMass (toUpper n p) = 1 / maxWeight p := by
    change ∑ i, p.weights i / maxWeight p = _
    rw [← Finset.sum_div,p.total_of_fintype]
  change (p.weights i / maxWeight p) / cubeMass (toUpper n p) = _
  rw [hm,div_div_div_cancel_right₀ (maxWeight_pos p).ne',div_one]

/-- The cone on the simplex, with its vertex at coordinate zero. -/
def simplexCone (n : ℕ) : C(I × Delta n, Delta (n+1)) where
  toFun z := mkDelta (Fin.cons (1-(z.1:ℝ)) (fun i ↦ (z.1:ℝ)*z.2.weights i))
    (by intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact sub_nonneg.mpr z.1.2.2
        · exact mul_nonneg z.1.2.1 (z.2.weights_nonneg j))
    (by simp [Fin.sum_univ_succ,← Finset.mul_sum, z.2.total_of_fintype])
  continuous_toFun := by
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    · exact (continuous_subtype_val.comp continuous_fst).mul
        ((StdSimplex.continuous_weights_apply ℝ j).comp continuous_snd)

theorem cone_succ {n : ℕ} (z : I × Delta n) (i) :
    (simplexCone n z).weights i.succ = (z.1:ℝ) * z.2.weights i := rfl

theorem cone_top {n : ℕ} (p : Delta n) : simplexCone n (1,p) = faceIn 0 p := by
  apply StdSimplex.ext
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact (sub_self (1 : ℝ)).trans ((faceIn_range 0 _).mp ⟨p,rfl⟩).symm
  · rw [cone_succ]
    change 1 * p.weights j = (Finsupp.mapDomain (0 : Fin (n+2)).succAbove p.weights) j.succ
    rw [one_mul, Fin.succAbove_zero, Finsupp.mapDomain_apply_of_injective (Fin.succ_injective _)]

end
end Submission.Obl.Configuration__existsPoweredPairDirection
