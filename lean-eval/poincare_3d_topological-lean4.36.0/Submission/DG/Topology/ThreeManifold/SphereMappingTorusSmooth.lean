-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ThreeManifold/SphereMappingTorus.lean, DifferentialGeometry/Topology/ThreeManifold/SphereMappingTorusSmooth.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Homeomorph.Lemmas
import Submission.DG.Topology.ThreeManifold.StandardFactors
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Submission.DG.Topology.Manifold.AddCircle.ParameterDerivative
import Submission.DG.Topology.Manifold.Homeomorph.Transport
import Submission.DG.Topology.Manifold.LocalDiffeomorph.Open
import Submission.DG.Topology.Manifold.Quotient

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/SphereMappingTorus.lean ======
section


noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

def sphereMappingTorusRel (f : SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo) :
    SphereTwo × Set.Icc (0 : ℝ) 1 → SphereTwo × Set.Icc (0 : ℝ) 1 → Prop :=
  fun p q => (p.2 : ℝ) = 1 ∧ (q.2 : ℝ) = 0 ∧ q.1 = f p.1

def sphereMappingTorusSetoid (f : SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo) :
    Setoid (SphereTwo × Set.Icc (0 : ℝ) 1) :=
  Relation.EqvGen.setoid (sphereMappingTorusRel f)

abbrev SphereMappingTorus (f : SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo) :=
  Quotient (sphereMappingTorusSetoid f)

structure SphereMappingTorusIsotopy where
  target : SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo
  isotopy : ℝ → SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo
  continuous_apply : Continuous fun p : SphereTwo × ℝ => isotopy p.2 p.1
  isotopy_zero : isotopy 0 = Diffeomorph.refl (𝓡 2) SphereTwo ∞
  isotopy_one : isotopy 1 = target

def sphereMappingTorusToCircle (D : SphereMappingTorusIsotopy) :
    SphereTwo × Set.Icc (0 : ℝ) 1 → SphereTwo × AddCircle (1 : ℝ) :=
  fun p => (D.isotopy (p.2 : ℝ) p.1, ((p.2 : ℝ) : AddCircle (1 : ℝ)))

theorem continuous_sphereMappingTorusToCircle (D : SphereMappingTorusIsotopy) :
    Continuous (sphereMappingTorusToCircle D) := by
  have hI : Continuous fun p : SphereTwo × Set.Icc (0 : ℝ) 1 => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hpair : Continuous fun p : SphereTwo × Set.Icc (0 : ℝ) 1 => (p.1, (p.2 : ℝ)) :=
    continuous_fst.prodMk hI
  refine Continuous.prodMk ?_ ?_
  · exact D.continuous_apply.comp hpair
  · exact (AddCircle.continuous_mk' (1 : ℝ)).comp hI

theorem sphereMappingTorusToCircle_eq_of_rel (D : SphereMappingTorusIsotopy)
    {p q : SphereTwo × Set.Icc (0 : ℝ) 1} (h : sphereMappingTorusRel D.target p q) :
    sphereMappingTorusToCircle D p = sphereMappingTorusToCircle D q := by
  obtain ⟨hp, hq, hpq⟩ := h
  simp only [sphereMappingTorusToCircle]
  rw [hp, hq, D.isotopy_one, D.isotopy_zero]
  simp only [Diffeomorph.coe_refl, id_eq, AddCircle.coe_period, AddCircle.coe_zero, hpq]

def sphereMappingTorusDescend (D : SphereMappingTorusIsotopy) :
    SphereMappingTorus D.target → SphereTwo × AddCircle (1 : ℝ) :=
  Quotient.lift (sphereMappingTorusToCircle D) fun _ _ h => by
    induction h with
    | rel x y hxy => exact sphereMappingTorusToCircle_eq_of_rel D hxy
    | refl x => rfl
    | symm x y hxy ih => exact ih.symm
    | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz

@[simp]
theorem sphereMappingTorusDescend_mk (D : SphereMappingTorusIsotopy)
    (p : SphereTwo × Set.Icc (0 : ℝ) 1) :
    sphereMappingTorusDescend D (Quotient.mk _ p) =
      (D.isotopy (p.2 : ℝ) p.1, ((p.2 : ℝ) : AddCircle (1 : ℝ))) := rfl

theorem continuous_sphereMappingTorusDescend (D : SphereMappingTorusIsotopy) :
    Continuous (sphereMappingTorusDescend D) :=
  Continuous.quotient_lift (continuous_sphereMappingTorusToCircle D) _

private lemma addCircle_one_coe_eq_coe {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : ((s : ℝ) : AddCircle (1 : ℝ)) = ((t : ℝ) : AddCircle (1 : ℝ))) :
    s = t ∨ (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1) := by
  have h01 : ((0 : ℝ) : AddCircle (1 : ℝ)) = ((1 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_zero, AddCircle.coe_period]
  have h0I : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨le_refl _, by norm_num⟩
  rcases lt_or_eq_of_le hs.2 with hslt | hseq
  · rcases lt_or_eq_of_le ht.2 with htlt | hteq
    · have hsI : s ∈ Set.Ico (0 : ℝ) (0 + 1) :=
        ⟨hs.1, by simpa only [zero_add] using hslt⟩
      have htI : t ∈ Set.Ico (0 : ℝ) (0 + 1) :=
        ⟨ht.1, by simpa only [zero_add] using htlt⟩
      exact Or.inl ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) hsI htI).mp h)
    · have hsI : s ∈ Set.Ico (0 : ℝ) (0 + 1) :=
        ⟨hs.1, by simpa only [zero_add] using hslt⟩
      have hsz : s = 0 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) hsI h0I).mp
        (h.trans (by rw [hteq]; exact h01.symm))
      exact Or.inr (Or.inr ⟨hsz, hteq⟩)
  · rcases lt_or_eq_of_le ht.2 with htlt | hteq
    · have htI : t ∈ Set.Ico (0 : ℝ) (0 + 1) :=
        ⟨ht.1, by simpa only [zero_add] using htlt⟩
      have htz : t = 0 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) htI h0I).mp
        ((hseq ▸ h).symm.trans h01.symm)
      exact Or.inr (Or.inl ⟨hseq, htz⟩)
    · exact Or.inl (hseq.trans hteq.symm)

theorem sphereMappingTorusDescend_injective (D : SphereMappingTorusIsotopy) :
    Function.Injective (sphereMappingTorusDescend D) := by
  intro x y hxy
  revert hxy
  refine Quotient.inductionOn x ?_
  intro p
  refine Quotient.inductionOn y ?_
  intro q hpq
  have hfst : D.isotopy (p.2 : ℝ) p.1 = D.isotopy (q.2 : ℝ) q.1 := by
    simpa only [sphereMappingTorusDescend, Quotient.lift_mk, sphereMappingTorusToCircle]
      using congrArg Prod.fst hpq
  have hsnd : ((p.2 : ℝ) : AddCircle (1 : ℝ)) = ((q.2 : ℝ) : AddCircle (1 : ℝ)) := by
    simpa only [sphereMappingTorusDescend, Quotient.lift_mk, sphereMappingTorusToCircle]
      using congrArg Prod.snd hpq
  rcases addCircle_one_coe_eq_coe p.2.2 q.2.2 hsnd with hst | ⟨hp1, hq0⟩ | ⟨hp0, hq1⟩
  · have hz : p = q := by
      refine Prod.ext ?_ (Subtype.ext hst)
      exact (D.isotopy (p.2 : ℝ)).injective (by rw [← hst] at hfst; exact hfst)
    rw [hz]
  · have hrel : sphereMappingTorusRel D.target p q := by
      refine ⟨hp1, hq0, ?_⟩
      rw [hp1, hq0, D.isotopy_one, D.isotopy_zero] at hfst
      simpa only [Diffeomorph.coe_refl, id_eq] using hfst.symm
    exact Quotient.sound (Relation.EqvGen.rel _ _ hrel)
  · have hrel : sphereMappingTorusRel D.target q p := by
      refine ⟨hq1, hp0, ?_⟩
      rw [hp0, hq1, D.isotopy_one, D.isotopy_zero] at hfst
      simpa only [Diffeomorph.coe_refl, id_eq] using hfst
    exact Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hrel))

theorem sphereMappingTorusDescend_surjective (D : SphereMappingTorusIsotopy) :
    Function.Surjective (sphereMappingTorusDescend D) := by
  rintro ⟨w, u⟩
  obtain ⟨t, ht, htu⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) u
  let z : SphereTwo := (D.isotopy t).symm w
  let p : SphereTwo × Set.Icc (0 : ℝ) 1 := (z, ⟨t, ⟨ht.1, le_of_lt ht.2⟩⟩)
  refine ⟨Quotient.mk _ p, ?_⟩
  have hval : ((p.2 : ℝ)) = t := rfl
  rw [sphereMappingTorusDescend, Quotient.lift_mk, sphereMappingTorusToCircle, hval]
  refine Prod.ext ?_ htu
  exact (D.isotopy t).apply_symm_apply w

theorem sphereMappingTorusDescend_bijective (D : SphereMappingTorusIsotopy) :
    Function.Bijective (sphereMappingTorusDescend D) :=
  ⟨sphereMappingTorusDescend_injective D, sphereMappingTorusDescend_surjective D⟩

def sphereMappingTorusHomeomorph (D : SphereMappingTorusIsotopy) :
    SphereMappingTorus D.target ≃ₜ SphereTwo × AddCircle (1 : ℝ) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (sphereMappingTorusDescend_bijective D))
    (continuous_sphereMappingTorusDescend D)

@[simp]
theorem sphereMappingTorusHomeomorph_apply (D : SphereMappingTorusIsotopy)
    (x : SphereMappingTorus D.target) :
    sphereMappingTorusHomeomorph D x = sphereMappingTorusDescend D x := rfl

theorem sphereMappingTorusHomeomorph_mk (D : SphereMappingTorusIsotopy)
    (p : SphereTwo × Set.Icc (0 : ℝ) 1) :
    sphereMappingTorusHomeomorph D (Quotient.mk _ p) =
      (D.isotopy (p.2 : ℝ) p.1, ((p.2 : ℝ) : AddCircle (1 : ℝ))) := by
  rw [sphereMappingTorusHomeomorph_apply, sphereMappingTorusDescend_mk]

def addCircleOneHomeomorphSphereOne :
    AddCircle (1 : ℝ) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (AddCircle.homeomorphCircle (T := (1 : ℝ)) (by norm_num)).trans circleSphereOneHomeomorph

def sphereMappingTorusHomeomorphSphereTwoTimesCircle (D : SphereMappingTorusIsotopy) :
    SphereMappingTorus D.target ≃ₜ SphereTwoTimesCircle :=
  (sphereMappingTorusHomeomorph D).trans
    (Homeomorph.prodCongr (Homeomorph.refl SphereTwo) addCircleOneHomeomorphSphereOne)

theorem sphereMappingTorusHomeomorphSphereTwoTimesCircle_apply (D : SphereMappingTorusIsotopy)
    (p : SphereTwo × Set.Icc (0 : ℝ) 1) :
    sphereMappingTorusHomeomorphSphereTwoTimesCircle D (Quotient.mk _ p) =
      (D.isotopy (p.2 : ℝ) p.1,
        addCircleOneHomeomorphSphereOne ((p.2 : ℝ) : AddCircle (1 : ℝ))) := by
  rw [sphereMappingTorusHomeomorphSphereTwoTimesCircle, Homeomorph.trans_apply,
    sphereMappingTorusHomeomorph_mk]
  rfl

theorem sphereMappingTorusHomeomorph_symm_apply (D : SphereMappingTorusIsotopy)
    (w : SphereTwo) (u : AddCircle (1 : ℝ)) :
    (sphereMappingTorusHomeomorph D).symm (w, u) =
      Quotient.mk _
        ((D.isotopy (AddCircle.equivIco (1 : ℝ) 0 u).val).symm w,
          ⟨(AddCircle.equivIco (1 : ℝ) 0 u).val,
            ⟨(AddCircle.equivIco (1 : ℝ) 0 u).property.1,
              le_of_lt (by
                simpa only [zero_add] using
                  (AddCircle.equivIco (1 : ℝ) 0 u).property.2)⟩⟩) := by
  refine (Homeomorph.symm_apply_eq (sphereMappingTorusHomeomorph D)).mpr ?_
  rw [sphereMappingTorusHomeomorph_mk]
  dsimp only
  rw [Prod.mk.injEq]
  exact ⟨((D.isotopy (AddCircle.equivIco (1 : ℝ) 0 u).val).apply_symm_apply w).symm,
    (AddCircle.coe_equivIco (a := (0 : ℝ)) (y := u)).symm⟩

theorem sphereMappingTorusHomeomorphSphereTwoTimesCircle_circleExp
    (D : SphereMappingTorusIsotopy) (p : SphereTwo × Set.Icc (0 : ℝ) 1) :
    sphereMappingTorusHomeomorphSphereTwoTimesCircle D (Quotient.mk _ p) =
      (D.isotopy (p.2 : ℝ) p.1,
        circleSphereOneHomeomorph (Circle.exp (2 * Real.pi * (p.2 : ℝ)))) := by
  rw [sphereMappingTorusHomeomorphSphereTwoTimesCircle_apply, addCircleOneHomeomorphSphereOne,
    Homeomorph.trans_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  congr 1
  ring_nf


def sphereMappingTorusIsotopyRefl : SphereMappingTorusIsotopy where
  target := Diffeomorph.refl (𝓡 2) SphereTwo ∞
  isotopy := fun _ => Diffeomorph.refl (𝓡 2) SphereTwo ∞
  continuous_apply := by
    simpa only [Diffeomorph.coe_refl, id_eq] using
      (continuous_fst : Continuous fun p : SphereTwo × ℝ => p.1)
  isotopy_zero := rfl
  isotopy_one := rfl

theorem sphereMappingTorusHomeomorphSphereTwoTimesCircle_refl_apply
    (p : SphereTwo × Set.Icc (0 : ℝ) 1) :
    sphereMappingTorusHomeomorphSphereTwoTimesCircle sphereMappingTorusIsotopyRefl
        (Quotient.mk _ p) =
      (p.1, addCircleOneHomeomorphSphereOne ((p.2 : ℝ) : AddCircle (1 : ℝ))) := by
  rw [sphereMappingTorusHomeomorphSphereTwoTimesCircle_apply]
  rfl

theorem sphereMappingTorusHomeomorphSphereTwoTimesCircle_refl :
    Nonempty
      (SphereMappingTorus (Diffeomorph.refl (𝓡 2) SphereTwo ∞) ≃ₜ SphereTwoTimesCircle) :=
  ⟨sphereMappingTorusHomeomorphSphereTwoTimesCircle sphereMappingTorusIsotopyRefl⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/SphereMappingTorus.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/SphereMappingTorusSmooth.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

private abbrev IC := (𝓡 2).prod 𝓘(ℝ, ℝ)

namespace SphereMappingTorusIsotopy

abbrev flatten (D : SphereMappingTorusIsotopy) : SphereMappingTorusIsotopy where
  target := D.target
  isotopy t := D.isotopy (Real.smoothTransition (3 * t - 1))
  continuous_apply := D.continuous_apply.comp
    (continuous_fst.prodMk (Real.smoothTransition.continuous.comp (by fun_prop)))
  isotopy_zero := by
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num)]
    exact D.isotopy_zero
  isotopy_one := by
    rw [Real.smoothTransition.one_of_one_le (by norm_num)]
    exact D.isotopy_one

theorem flatten_lower (D : SphereMappingTorusIsotopy) {t : ℝ} (ht : t ≤ 1 / 3) :
    D.flatten.isotopy t = Diffeomorph.refl (𝓡 2) SphereTwo ∞ := by
  change D.isotopy (Real.smoothTransition (3 * t - 1)) = _
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  exact D.isotopy_zero

theorem flatten_upper (D : SphereMappingTorusIsotopy) {t : ℝ} (ht : 2 / 3 ≤ t) :
    D.flatten.isotopy t = D.target := by
  change D.isotopy (Real.smoothTransition (3 * t - 1)) = _
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  exact D.isotopy_one

theorem contMDiff_flatten_apply (D : SphereMappingTorusIsotopy)
    (hD : ContMDiff IC (𝓡 2) ∞ (fun p : SphereTwo × ℝ => D.isotopy p.2 p.1)) :
    ContMDiff IC (𝓡 2) ∞ (fun p : SphereTwo × ℝ => D.flatten.isotopy p.2 p.1) :=
  hD.comp (contMDiff_fst.prodMk
    (Real.smoothTransition.contDiff.contMDiff.comp
      (contMDiff_const.mul contMDiff_snd |>.sub contMDiff_const)))

theorem contMDiff_flatten_symm_apply (D : SphereMappingTorusIsotopy)
    (hD : ContMDiff IC (𝓡 2) ∞ (fun p : SphereTwo × ℝ => (D.isotopy p.2).symm p.1)) :
    ContMDiff IC (𝓡 2) ∞ (fun p : SphereTwo × ℝ => (D.flatten.isotopy p.2).symm p.1) :=
  hD.comp (contMDiff_fst.prodMk
    (Real.smoothTransition.contDiff.contMDiff.comp
      (contMDiff_const.mul contMDiff_snd |>.sub contMDiff_const)))

end SphereMappingTorusIsotopy

def sphereMappingTorusSeamDomain : TopologicalSpace.Opens (SphereTwo × ℝ) :=
  ⟨univ ×ˢ Ioo (-(1 / 4 : ℝ)) (1 / 4), isOpen_univ.prod isOpen_Ioo⟩

def sphereMappingTorusSeam
    (f : SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo)
    (p : sphereMappingTorusSeamDomain) : SphereMappingTorus f :=
  if ht : 0 ≤ p.val.2 then
    Quotient.mk _ (p.val.1, ⟨p.val.2, ht, by linarith [p.property.2.2]⟩)
  else
    Quotient.mk _ (f.symm p.val.1,
      ⟨1 + p.val.2, by linarith [p.property.2.1], by linarith [not_le.mp ht]⟩)

theorem sphereMappingTorusHomeomorph_flatten_seam (D : SphereMappingTorusIsotopy)
    (p : sphereMappingTorusSeamDomain) :
    sphereMappingTorusHomeomorph D.flatten (sphereMappingTorusSeam D.target p) =
      (p.val.1, (p.val.2 : AddCircle (1 : ℝ))) := by
  unfold sphereMappingTorusSeam
  split_ifs with ht
  · change (D.flatten.isotopy p.val.2 p.val.1, (p.val.2 : AddCircle (1 : ℝ))) = _
    rw [D.flatten_lower (by linarith [p.property.2.2])]
    rfl
  · change (D.flatten.isotopy (1 + p.val.2) (D.target.symm p.val.1),
      ((1 + p.val.2 : ℝ) : AddCircle (1 : ℝ))) = _
    rw [D.flatten_upper (by linarith [p.property.2.1]), D.target.apply_symm_apply]
    refine Prod.ext (by rfl) ?_
    simp only [AddCircle.coe_add, AddCircle.coe_period, zero_add]

private theorem isLocalDiffeomorph_sphere_prod_circle :
    IsLocalDiffeomorph IC IC ∞
      (fun p : SphereTwo × ℝ => (p.1, (p.2 : AddCircle (1 : ℝ)))) := by
  intro p
  obtain ⟨d, hp, hd⟩ := AddCircle.isLocalDiffeomorph_coe p.2
  let F : PartialDiffeomorph IC IC (SphereTwo × ℝ) (SphereTwo × AddCircle (1 : ℝ)) ∞ :=
    { toPartialEquiv := (PartialEquiv.refl SphereTwo).prod d.toPartialEquiv
      open_source := isOpen_univ.prod d.open_source
      open_target := isOpen_univ.prod d.open_target
      contMDiffOn_toFun := contMDiff_fst.contMDiffOn.prodMk
        (d.contMDiffOn_toFun.comp contMDiff_snd.contMDiffOn (fun _ h => h.2))
      contMDiffOn_invFun := contMDiff_fst.contMDiffOn.prodMk
        (d.contMDiffOn_invFun.comp contMDiff_snd.contMDiffOn (fun _ h => h.2)) }
  refine ⟨F, ⟨mem_univ _, hp⟩, ?_⟩
  intro q hq
  exact Prod.ext rfl (hd hq.2)

@[instance_reducible]
def sphereMappingTorusChartedSpace (D : SphereMappingTorusIsotopy) :
    ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (SphereMappingTorus D.target) :=
  DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace
    (sphereMappingTorusHomeomorph D)

def sphereMappingTorusDiffeomorph (D : SphereMappingTorusIsotopy) :
    let _ := sphereMappingTorusChartedSpace D
    Diffeomorph IC IC (SphereMappingTorus D.target) (SphereTwo × AddCircle (1 : ℝ)) ∞ :=
  DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph
    (I := IC) (n := ∞) (sphereMappingTorusHomeomorph D)

theorem sphereMappingTorusSeam_isLocalDiffeomorph (D : SphereMappingTorusIsotopy) :
    let _ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (SphereMappingTorus D.target) :=
      sphereMappingTorusChartedSpace D.flatten
    IsLocalDiffeomorph IC IC ∞ (sphereMappingTorusSeam D.target) := by
  let _ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (SphereMappingTorus D.target) :=
      sphereMappingTorusChartedSpace D.flatten
  have hproj := DifferentialGeometry.isLocalDiffeomorph_restrict_open
    sphereMappingTorusSeamDomain
    (isLocalDiffeomorph_sphere_prod_circle.isLocalDiffeomorphOn sphereMappingTorusSeamDomain)
  have h := DifferentialGeometry.isLocalDiffeomorph_comp
    (sphereMappingTorusDiffeomorph D.flatten).symm.isLocalDiffeomorph hproj
  have heq : (sphereMappingTorusDiffeomorph D.flatten).symm ∘
      (fun p : sphereMappingTorusSeamDomain => (p.val.1, (p.val.2 : AddCircle (1 : ℝ)))) =
        sphereMappingTorusSeam D.target := by
    funext p
    apply (sphereMappingTorusHomeomorph D.flatten).injective
    change sphereMappingTorusHomeomorph D.flatten
      ((sphereMappingTorusHomeomorph D.flatten).symm _) = _
    rw [Homeomorph.apply_symm_apply, sphereMappingTorusHomeomorph_flatten_seam]
  rw [heq] at h
  exact h


namespace SphereMappingTorusIsotopy

def track (D : SphereMappingTorusIsotopy)
    (hD : ContMDiff IC (𝓡 2) ∞ (fun p : SphereTwo × ℝ => D.isotopy p.2 p.1))
    (hDi : ContMDiff IC (𝓡 2) ∞ (fun p : SphereTwo × ℝ => (D.isotopy p.2).symm p.1)) :
    Diffeomorph IC IC (SphereTwo × ℝ) (SphereTwo × ℝ) ∞ where
  toFun p := (D.isotopy p.2 p.1, p.2)
  invFun p := ((D.isotopy p.2).symm p.1, p.2)
  left_inv p := Prod.ext ((D.isotopy p.2).symm_apply_apply p.1) rfl
  right_inv p := Prod.ext ((D.isotopy p.2).apply_symm_apply p.1) rfl
  contMDiff_toFun := hD.prodMk contMDiff_snd
  contMDiff_invFun := hDi.prodMk contMDiff_snd

end SphereMappingTorusIsotopy

def sphereMappingTorusInteriorDomain : TopologicalSpace.Opens (SphereTwo × ℝ) :=
  ⟨univ ×ˢ Ioo (0 : ℝ) 1, isOpen_univ.prod isOpen_Ioo⟩

def sphereMappingTorusInterior
    (f : SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo)
    (p : sphereMappingTorusInteriorDomain) : SphereMappingTorus f :=
  Quotient.mk _ (p.val.1, ⟨p.val.2, p.property.2.1.le, p.property.2.2.le⟩)

theorem sphereMappingTorusHomeomorph_interior (D : SphereMappingTorusIsotopy)
    (p : sphereMappingTorusInteriorDomain) :
    sphereMappingTorusHomeomorph D (sphereMappingTorusInterior D.target p) =
      (D.isotopy p.val.2 p.val.1, (p.val.2 : AddCircle (1 : ℝ))) := rfl

theorem sphereMappingTorusInterior_isLocalDiffeomorph (D : SphereMappingTorusIsotopy)
    (hD : ContMDiff IC (𝓡 2) ∞ (fun p : SphereTwo × ℝ => D.isotopy p.2 p.1))
    (hDi : ContMDiff IC (𝓡 2) ∞ (fun p : SphereTwo × ℝ => (D.isotopy p.2).symm p.1)) :
    let _ := sphereMappingTorusChartedSpace D
    IsLocalDiffeomorph IC IC ∞ (sphereMappingTorusInterior D.target) := by
  let _ := sphereMappingTorusChartedSpace D
  have hfull := DifferentialGeometry.isLocalDiffeomorph_comp
    isLocalDiffeomorph_sphere_prod_circle (D.track hD hDi).isLocalDiffeomorph
  have hres := DifferentialGeometry.isLocalDiffeomorph_restrict_open
    sphereMappingTorusInteriorDomain (hfull.isLocalDiffeomorphOn sphereMappingTorusInteriorDomain)
  have h := DifferentialGeometry.isLocalDiffeomorph_comp
    (sphereMappingTorusDiffeomorph D).symm.isLocalDiffeomorph hres
  have heq : (sphereMappingTorusDiffeomorph D).symm ∘
      (fun p : sphereMappingTorusInteriorDomain =>
        (D.isotopy p.val.2 p.val.1, (p.val.2 : AddCircle (1 : ℝ)))) =
        sphereMappingTorusInterior D.target := by
    funext p
    apply (sphereMappingTorusHomeomorph D).injective
    change sphereMappingTorusHomeomorph D ((sphereMappingTorusHomeomorph D).symm _) = _
    rw [Homeomorph.apply_symm_apply, sphereMappingTorusHomeomorph_interior]
  change IsLocalDiffeomorph IC IC ∞ ((sphereMappingTorusDiffeomorph D).symm ∘
    (fun p : sphereMappingTorusInteriorDomain =>
      (D.isotopy p.val.2 p.val.1, (p.val.2 : AddCircle (1 : ℝ))))) at h
  rw [heq] at h
  exact h

theorem sphereMappingTorus_interior_seam_cover
    (f : SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo) :
    range (sphereMappingTorusInterior f) ∪ range (sphereMappingTorusSeam f) = univ := by
  apply eq_univ_of_forall
  intro q
  induction q using Quotient.inductionOn with
  | h p =>
    by_cases hz : p.2.val = 0
    · right
      refine ⟨⟨(p.1, 0), mem_univ _, by norm_num⟩, ?_⟩
      simp only [sphereMappingTorusSeam, le_refl, dite_true]
      congr 1
      exact Prod.ext rfl (Subtype.ext hz.symm)
    · by_cases ho : p.2.val = 1
      · right
        refine ⟨⟨(f p.1, 0), mem_univ _, by norm_num⟩, ?_⟩
        simp only [sphereMappingTorusSeam, le_refl, dite_true]
        exact Quotient.sound (Relation.EqvGen.symm _ _
          (Relation.EqvGen.rel _ _ ⟨ho, rfl, rfl⟩))
      · left
        refine ⟨⟨(p.1, p.2.val), mem_univ _,
          lt_of_le_of_ne p.2.property.1 (Ne.symm hz), lt_of_le_of_ne p.2.property.2 ho⟩, ?_⟩
        rfl

theorem sphereMappingTorus_flatten_smooth_charts (D : SphereMappingTorusIsotopy)
    (hD : ContMDiff IC (𝓡 2) ∞ (fun p : SphereTwo × ℝ => D.isotopy p.2 p.1))
    (hDi : ContMDiff IC (𝓡 2) ∞ (fun p : SphereTwo × ℝ => (D.isotopy p.2).symm p.1)) :
    let _ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (SphereMappingTorus D.target) :=
      sphereMappingTorusChartedSpace D.flatten
    IsManifold IC ∞ (SphereMappingTorus D.target) ∧
      IsLocalDiffeomorph IC IC ∞ (sphereMappingTorusInterior D.target) ∧
      IsLocalDiffeomorph IC IC ∞ (sphereMappingTorusSeam D.target) := by
  let _ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (SphereMappingTorus D.target) :=
    sphereMappingTorusChartedSpace D.flatten
  refine ⟨?_, ?_, sphereMappingTorusSeam_isLocalDiffeomorph D⟩
  · exact DifferentialGeometry.Manifold.Homeomorph.instIsManifoldPullback
      (I := IC) (n := ∞) (sphereMappingTorusHomeomorph D.flatten)
  · exact sphereMappingTorusInterior_isLocalDiffeomorph D.flatten
      (D.contMDiff_flatten_apply hD) (D.contMDiff_flatten_symm_apply hDi)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/SphereMappingTorusSmooth.lean ======
