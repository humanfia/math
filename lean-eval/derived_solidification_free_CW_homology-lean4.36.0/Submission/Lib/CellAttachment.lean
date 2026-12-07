import Mathlib
import ChallengeDeps

/-!+# Cell-attachment interfaces for complex-valued functors

These definitions name the concrete pushout squares and canonical cone maps
used in excision and comparison arguments. No excision assertion is assumed
or proved here.
-/

noncomputable section

namespace Submission.Lib.CellAttachment

open CategoryTheory CategoryTheory.Limits

abbrev point : TopCat := TopCat.of PUnit.{1}

abbrev empty : TopCat := TopCat.of PEmpty.{1}

abbrev cube (n : ℕ) : TopCat := TopCat.of (Fin n → Set.Icc (0 : ℝ) 1)

def projection (X : TopCat) : X ⟶ point :=
  TopCat.ofHom (ContinuousMap.const X PUnit.unit)

/-- The maximum-norm disk, matching the disks in `Topology.CWComplex`. -/
abbrev disk (n : ℕ) : TopCat :=
  TopCat.of (Metric.closedBall (0 : Fin n → ℝ) 1)

abbrev boundary (n : ℕ) : TopCat :=
  TopCat.of (Metric.sphere (0 : Fin n → ℝ) 1)

def boundaryInclusion (n : ℕ) : boundary n ⟶ disk n :=
  TopCat.ofHom ⟨fun x ↦ ⟨x.1, Metric.sphere_subset_closedBall x.2⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- A compact metrizable Hausdorff pushout attaching a single standard cell.
The zero-dimensional case, whose boundary is empty, is included. -/
structure Square where
  dim : ℕ
  base : TopCat
  space : TopCat
  compact_base : CompactSpace base
  t2_base : T2Space base
  metrizable_base : TopologicalSpace.MetrizableSpace base
  compact_space : CompactSpace space
  t2_space : T2Space space
  metrizable_space : TopologicalSpace.MetrizableSpace space
  attaching : boundary dim ⟶ base
  inclusion : base ⟶ space
  characteristic : disk dim ⟶ space
  isPushout : IsPushout attaching (boundaryInclusion dim) inclusion characteristic

/-- The relation-and-gluing short complex of the image of an attaching square. -/
def shortComplex {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    (F : TopCat ⥤ C) (s : Square) : ShortComplex C :=
  ShortComplex.mk
    (biprod.lift (F.map s.attaching) (-F.map (boundaryInclusion s.dim)))
    (biprod.desc (F.map s.inclusion) (F.map s.characteristic)) (by
      rw [biprod.lift_desc, Preadditive.neg_comp, ← F.map_comp, ← F.map_comp,
        s.isPushout.w, add_neg_cancel])

/-- Condensed exactness is kept separate from the complex-level model lemma. -/
def FreeExact : Prop :=
  ∀ s : Square,
    (shortComplex LightCondensed.Solid.freeLightCondAbOfTopFunctor s).ShortExact

/-- Excision concerns the canonical map with the zero nullhomotopy. -/
def Excisive (K : TopCat ⥤ CochainComplex LightCondAb ℤ) : Prop :=
  ∀ s : Square,
    QuasiIso (CochainComplex.mappingCone.descShortComplex (shortComplex K s))

def CubeInvariant (K : TopCat ⥤ CochainComplex LightCondAb ℤ) : Prop :=
  ∀ n : ℕ, QuasiIso (K.map (projection (cube n)))

end Submission.Lib.CellAttachment
