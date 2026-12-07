import Mathlib
import Submission.Lib.DiffeomorphismLoops

open Set Function Metric Filter
open scoped ContDiff Manifold Topology
open Submission.Lib.DiffeomorphismLoops

namespace Submission.Obl.Sphere__straightenContraction

noncomputable section

abbrev V := EuclideanSpace ℝ (Fin 4)
abbrev B := unitInterval × unitInterval
abbrev parameterModel := (𝓡∂ 1).prod (𝓡∂ 1)

def square : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

def parameters (p : ℝ × ℝ) : B :=
  (projIcc 0 1 zero_le_one p.1, projIcc 0 1 zero_le_one p.2)

def coordinates (b : B) : ℝ × ℝ := (b.1, b.2)

theorem coordinates_mem (b : B) : coordinates b ∈ square := ⟨b.1.property, b.2.property⟩

theorem parameters_coordinates (b : B) : parameters (coordinates b) = b := by
  simp [coordinates, parameters]

theorem coordinates_smooth : ContMDiff parameterModel 𝓘(ℝ, ℝ × ℝ) ∞ coordinates :=
  (contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space
    (contMDiff_subtypeVal_Icc.comp contMDiff_snd)

theorem parameters_smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) parameterModel ∞ parameters square :=
  (contMDiffOn_projIcc.comp contDiff_fst.contDiffOn.contMDiffOn (s := square) (fun _ h ↦ h.1)).prodMk
    (contMDiffOn_projIcc.comp contDiff_snd.contDiffOn.contMDiffOn (s := square) (fun _ h ↦ h.2))

abbrev poleChart (a : Sphere) := chartAt V a

theorem poleChart_target (a : Sphere) : (poleChart a).target = univ := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact stereographic'_target (-a)

set_option backward.isDefEq.respectTransparency false in
theorem poleChart_center (a : Sphere) : poleChart a a = 0 := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5)) = 4 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  change stereographic' 4 (-a) a = 0
  dsimp [stereographic']
  rw [stereographic_neg_apply]
  exact (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 4
    (ne_zero_of_mem_unit_sphere (-a))).repr.map_zero

theorem fromChart_mem (a : Sphere) (y : V) : (poleChart a).symm y ∈ (poleChart a).source :=
  (poleChart a).map_target (by rw [poleChart_target]; trivial)

theorem toChart_fromChart (a : Sphere) (y : V) : poleChart a ((poleChart a).symm y) = y :=
  (poleChart a).right_inv (by rw [poleChart_target]; trivial)

theorem fromChart_zero (a : Sphere) : (poleChart a).symm 0 = a := by
  rw [← poleChart_center a]
  exact (poleChart a).left_inv (mem_chart_source V a)

theorem fromChart_smooth (a : Sphere) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (poleChart a).symm := by
  have h := contMDiffOn_chart_symm (I := 𝓡 4) (n := ∞) (x := a)
  rwa [show (chartAt V a).target = univ from poleChart_target a, contMDiffOn_univ] at h

theorem coordinate_firstJet {a : Sphere} {f : Equiv.Perm Sphere}
    (hf : MDifferentiableAt (𝓡 4) (𝓡 4) f a) (hj : FixesFirstJet a f) :
    HasFDerivAt (fun y : V ↦ poleChart a (f ((poleChart a).symm y)))
      (ContinuousLinearMap.id ℝ V) 0 := by
  have h := hf.hasMFDerivAt.2
  rw [hj.2] at h
  change HasFDerivWithinAt (fun y : V ↦ poleChart (f a) (f ((poleChart a).symm y)))
    (ContinuousLinearMap.id ℝ V) (range (𝓡 4)) (poleChart a a) at h
  simpa [hj.1, poleChart_center] using h

/-- The sphere family evaluated on the inverse chart with real parameters. -/
def inChart {g : SphereLoop} (k : Deformation g) (a : Sphere) (z : (ℝ × ℝ) × V) : Sphere :=
  k.perm (parameters z.1) ((poleChart a).symm z.2)

theorem inChart_smooth {g : SphereLoop} (k : Deformation g) (a : Sphere) :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × V) (𝓡 4) ∞ (inChart k a) (square ×ˢ univ) := by
  have hpar := parameters_smooth.comp
    (contDiff_fst (𝕜 := ℝ) (E := ℝ × ℝ) (F := V)).contDiffOn.contMDiffOn
    (mapsTo_fst_prod (s := square) (t := univ))
  have hj := (fromChart_smooth a).comp (contDiff_snd (E := ℝ × ℝ) (F := V)).contMDiff
  exact (k.smooth.comp contMDiff_prod_assoc).comp_contMDiffOn (hpar.prodMk hj.contMDiffOn)

/-- Use one chart neighbourhood for the initial fixed set and all output charts. -/
theorem common_chart_domain {g : SphereLoop} (k : Deformation g) (a : Sphere)
    (ha : ∀ b, k.perm b a = a) {U : Set Sphere} (hU : IsOpen U) (haU : a ∈ U) :
    ∃ u : Set V, IsOpen u ∧ 0 ∈ u ∧ (∀ v ∈ u, (poleChart a).symm v ∈ U) ∧
      MapsTo (inChart k a) (square ×ˢ u) (poleChart a).source := by
  have hs : IsCompact square := isCompact_Icc.prod isCompact_Icc
  have hcont := (inChart_smooth k a).continuousOn
  obtain ⟨v, hv, hmaps⟩ := generalized_tube_lemma_right hs (isCompact_singleton (x := (0 : V)))
    (t' := (univ : Set V)) (n := inChart k a ⁻¹' (poleChart a).source) (by
      rw [mem_nhdsSetWithin_iff_forall]
      rintro ⟨b, z⟩ ⟨hb, hz⟩
      obtain rfl : z = 0 := hz
      apply (hcont (b, 0) ⟨hb, trivial⟩).preimage_mem_nhdsWithin
      apply (poleChart a).open_source.mem_nhds
      simp [inChart, fromChart_zero, ha])
  rw [nhdsSetWithin_singleton, nhdsWithin_univ] at hv
  have hU' : (poleChart a).symm ⁻¹' U ∈ 𝓝 (0 : V) :=
    (fromChart_smooth a).continuous.continuousAt.preimage_mem_nhds
      (hU.mem_nhds (by simpa [fromChart_zero] using haU))
  obtain ⟨u, hu, huOpen, h0⟩ := _root_.mem_nhds_iff.mp (inter_mem hv hU')
  exact ⟨u, huOpen, h0, fun y hy ↦ (hu hy).2,
    fun z hz ↦ hmaps ⟨hz.1, (hu hz.2).1⟩⟩

def displacement {g : SphereLoop} (k : Deformation g) (a : Sphere) (p : ℝ × ℝ) (y : V) : V :=
  poleChart a (inChart k a (p, y)) - y

theorem displacement_smooth {g : SphereLoop} (k : Deformation g) (a : Sphere) {u : Set V}
    (hmaps : MapsTo (inChart k a) (square ×ˢ u) (poleChart a).source) :
    ContDiffOn ℝ ∞ (displacement k a).uncurry (square ×ˢ u) := by
  have h := contMDiffOn_chart (x := a) (I := 𝓡 4) (n := ∞) |>.comp
    ((inChart_smooth k a).mono (prod_mono_right (subset_univ u))) hmaps
  exact (contMDiffOn_iff_contDiffOn.mp h).sub contDiffOn_snd

theorem displacement_zero {g : SphereLoop} (k : Deformation g) (a : Sphere)
    (hj : ∀ b, FixesFirstJet a (k.perm b)) (p : ℝ × ℝ) : displacement k a p 0 = 0 := by
  simp [displacement, inChart, fromChart_zero, (hj _).1, poleChart_center]

theorem displacement_derivative {g : SphereLoop} (k : Deformation g) (a : Sphere)
    (hj : ∀ b, FixesFirstJet a (k.perm b)) (p : ℝ × ℝ) :
    HasFDerivAt (displacement k a p) (0 : V →L[ℝ] V) 0 := by
  have hf : ContMDiff (𝓡 4) (𝓡 4) ∞ (k.perm (parameters p)) :=
    k.smooth.comp (contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id))
  have h := coordinate_firstJet (hf.mdifferentiable (by simp) a) (hj (parameters p))
  simpa only [displacement, inChart, Pi.sub_apply, id_eq, sub_self] using! h.sub (hasFDerivAt_id (𝕜 := ℝ) (0 : V))

end

end Submission.Obl.Sphere__straightenContraction
