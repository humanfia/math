import Submission.Tower.Cohomology.LocallyConstantClassAPI

/-!
# Pullback in locally constant cohomology

A continuous group homomorphism induces pullback on locally constant
inhomogeneous cochains.  This file checks compatibility with the differential
and constructs the induced degree-two map on the concrete cocycle quotient.
-/

set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

namespace Submission.Tower.LocallyConstantGroupPullback

open LocallyConstantCochains
open LocallyConstantClassAPI

variable (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable (A : Type) [AddCommGroup A]

/-- Pullback of locally constant cochains along a continuous group
homomorphism. -/
def cochainPullback (f : G →* H) (hf : Continuous f) (n : ℕ) :
    Cochain H A n →ₗ[ℤ] Cochain G A n where
  toFun φ :=
    LocallyConstant.comap
      ⟨fun gs : Fin n → G => fun i : Fin n => f (gs i), by
        simpa using continuous_pi fun i : Fin n =>
          hf.comp (continuous_apply i)⟩ φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem cochainPullback_apply (f : G →* H) (hf : Continuous f) (n : ℕ)
    (φ : Cochain H A n) (g : Fin n → G) :
    cochainPullback G H A f hf n φ g = φ (fun i => f (g i)) := rfl

theorem cochainPullback_contractNth (f : G →* H) (n : ℕ)
    (j : Fin (n + 1)) (g : Fin (n + 1) → G) :
    (fun i : Fin n => f ((Fin.contractNth j (· * ·) g) i)) =
      Fin.contractNth j (· * ·) (fun i => f (g i)) := by
  ext i
  exact congrFun
    (Fin.comp_contractNth (opα := (· * ·)) (opβ := (· * ·))
      (f := f) (hf := fun x y => map_mul f x y) j g) i

/-- Pullback commutes with the inhomogeneous differential. -/
theorem cochainPullback_comm_d (f : G →* H) (hf : Continuous f) (n : ℕ) :
    (d G A n).comp (cochainPullback G H A f hf n) =
      (cochainPullback G H A f hf (n + 1)).comp (d H A n) := by
  ext φ g
  change
    φ (fun i : Fin n => f (g i.succ)) +
        (Finset.univ : Finset (Fin (n + 1))).sum
          (fun j : Fin (n + 1) =>
            (-1 : ℤ) ^ ((j : ℕ) + 1) •
              φ (fun i : Fin n =>
                f ((Fin.contractNth j (· * ·) g) i))) =
      φ (fun i : Fin n => f (g i.succ)) +
        (Finset.univ : Finset (Fin (n + 1))).sum
          (fun j : Fin (n + 1) =>
            (-1 : ℤ) ^ ((j : ℕ) + 1) •
              φ (Fin.contractNth j (· * ·) (fun i => f (g i))))
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j _
  congr 1
  exact congrArg φ (cochainPullback_contractNth G H f n j g)

/-- Pullback on cocycles. -/
def cocyclePullback (f : G →* H) (hf : Continuous f) (n : ℕ) :
    Cocycles H A n →ₗ[ℤ] Cocycles G A n where
  toFun c :=
    ⟨cochainPullback G H A f hf n c.1, by
      change d G A n (cochainPullback G H A f hf n c.1) = 0
      have hc : d H A n c.1 = 0 := c.2
      have hcomm := LinearMap.congr_fun
        (cochainPullback_comm_d G H A f hf n) c.1
      simp only [LinearMap.comp_apply] at hcomm
      rw [hc] at hcomm
      simpa using hcomm⟩
  map_add' _ _ := by
    apply Subtype.ext
    rfl
  map_smul' _ _ := by
    apply Subtype.ext
    rfl

theorem cocyclePullback_preserves_degreeTwoBoundaries
    (f : G →* H) (hf : Continuous f) :
    coboundariesInCocycles H A 2 ≤
      (coboundariesInCocycles G A 2).comap
        (cocyclePullback G H A f hf 2) := by
  intro c hc
  change (c.1 : Cochain H A 2) ∈ Coboundaries H A 2 at hc
  change cochainPullback G H A f hf 2 c.1 ∈ Coboundaries G A 2
  change _ ∈ LinearMap.range (d G A 1)
  change (c.1 : Cochain H A 2) ∈ LinearMap.range (d H A 1) at hc
  rcases hc with ⟨b, hb⟩
  refine ⟨cochainPullback G H A f hf 1 b, ?_⟩
  have hcomm := LinearMap.congr_fun
    (cochainPullback_comm_d G H A f hf 1) b
  exact hcomm.trans (congrArg (cochainPullback G H A f hf 2) hb)

/-- Inflation/pullback on the concrete degree-two cohomology quotient. -/
noncomputable def inflationTwo (f : G →* H) (hf : Continuous f) :
    Cohomology H A 2 →ₗ[ℤ] Cohomology G A 2 :=
  (coboundariesInCocycles H A 2).mapQ
    (coboundariesInCocycles G A 2)
    (cocyclePullback G H A f hf 2)
    (cocyclePullback_preserves_degreeTwoBoundaries G H A f hf)

theorem inflationTwo_classMap (f : G →* H) (hf : Continuous f)
    (c : Cocycles H A 2) :
    inflationTwo G H A f hf (classMap H A 2 c) =
      classMap G A 2 (cocyclePullback G H A f hf 2 c) := by
  exact LinearMap.congr_fun
    (Submodule.mapQ_mkQ
      (p := coboundariesInCocycles H A 2)
      (q := coboundariesInCocycles G A 2)
      (f := cocyclePullback G H A f hf 2)
      (h := cocyclePullback_preserves_degreeTwoBoundaries G H A f hf)) c

end Submission.Tower.LocallyConstantGroupPullback
