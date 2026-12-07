import Submission.Port.RealIrreducible
import Submission.Obl.equator_fatou_free_points_accumulate.Assembly
import Submission.Obl.parabolic_basin_jordan_boundary

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Fatou components of the filled Julia set

Basic bookkeeping for the components of `interior K`, where `K = filledJulia c` is the set of
points with bounded `Tantibar c`-orbit: forward images, closures, and the characteristic
component `fcomp c c`.
-/

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.equator_fatou_free_points_accumulate

open Submission.Obl.parabolic_basin_jordan_boundary (filledJulia)

/-- The Fatou component (component of the interior of the filled Julia set) of `v`. -/
abbrev fcomp (c v : ℂ) : Set ℂ := connectedComponentIn (interior (filledJulia c)) v

lemma filledSet_eq_filledJulia (c : ℂ) : filledSet c = filledJulia c := rfl

lemma isOpen_fcomp (c v : ℂ) : IsOpen (fcomp c v) :=
  isOpen_interior.connectedComponentIn

lemma fcomp_subset_interior (c v : ℂ) : fcomp c v ⊆ interior (filledJulia c) :=
  connectedComponentIn_subset _ _

lemma fcomp_subset (c v : ℂ) : fcomp c v ⊆ filledJulia c :=
  (fcomp_subset_interior c v).trans interior_subset

lemma closure_fcomp_subset (c v : ℂ) : closure (fcomp c v) ⊆ filledJulia c :=
  closure_minimal (fcomp_subset c v) (Submission.Obl.parabolic_basin_jordan_boundary.isClosed_filledJulia c)

lemma mem_fcomp {c v : ℂ} (hv : v ∈ interior (filledJulia c)) : v ∈ fcomp c v :=
  mem_connectedComponentIn hv

lemma fcomp_eq_of_mem {c v w : ℂ} (h : w ∈ fcomp c v) : fcomp c w = fcomp c v :=
  (connectedComponentIn_eq h).symm

lemma isPreconnected_fcomp (c v : ℂ) : IsPreconnected (fcomp c v) :=
  isPreconnected_connectedComponentIn

/-- Two Fatou components are equal or disjoint. -/
lemma fcomp_eq_of_not_disjoint {c v w : ℂ} (h : ¬ Disjoint (fcomp c v) (fcomp c w)) :
    fcomp c v = fcomp c w := by
  obtain ⟨x, hxv, hxw⟩ := Set.not_disjoint_iff.mp h
  rw [← fcomp_eq_of_mem hxv, ← fcomp_eq_of_mem hxw]

/-- An open set meeting the closure of a Fatou component meets the component. -/
lemma fcomp_eq_of_mem_closure {c v w : ℂ} (hw : w ∈ interior (filledJulia c))
    (h : w ∈ closure (fcomp c v)) : fcomp c w = fcomp c v := by
  have := Submission.Obl.parabolic_boundary_conjugacy_germs.closure_component_inter_subset
    isOpen_interior v ⟨h, hw⟩
  exact fcomp_eq_of_mem this

/-- A point of the closure of a Fatou component which is not in the component is not in
`interior K`. -/
lemma not_mem_interior_of_mem_closure_fcomp {c v w : ℂ} (hv : v ∈ interior (filledJulia c))
    (h : w ∈ closure (fcomp c v)) (hn : w ∉ fcomp c v) : w ∉ interior (filledJulia c) := by
  intro hw
  apply hn
  rw [← fcomp_eq_of_mem_closure hw h]
  exact mem_fcomp hw

lemma iterate_mem_interior {c w : ℂ} (hw : w ∈ interior (filledJulia c)) (n : ℕ) :
    (Tantibar c)^[n] w ∈ interior (filledJulia c) :=
  Submission.Obl.parabolic_basin_jordan_boundary.mapsTo_interior_filledJulia c n hw

/-- Forward iterates map a Fatou component into the Fatou component of the image. -/
lemma mapsTo_fcomp (c : ℂ) {v : ℂ} (hv : v ∈ interior (filledJulia c)) (n : ℕ) :
    MapsTo ((Tantibar c)^[n]) (fcomp c v) (fcomp c ((Tantibar c)^[n] v)) := by
  have hcont : Continuous ((Tantibar c)^[n]) :=
    (Submission.Obl.parabolic_characteristic_component_properties.continuous_tantibar c).iterate n
  have hsub : (Tantibar c)^[n] '' fcomp c v ⊆ fcomp c ((Tantibar c)^[n] v) :=
    ((isPreconnected_fcomp c v).image _ hcont.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_fcomp hv))
      (by rintro _ ⟨u, hu, rfl⟩; exact iterate_mem_interior (fcomp_subset_interior c v hu) n)
  exact mapsTo_iff_image_subset.mpr hsub

lemma mapsTo_closure_fcomp (c : ℂ) {v : ℂ} (hv : v ∈ interior (filledJulia c)) (n : ℕ) :
    MapsTo ((Tantibar c)^[n]) (closure (fcomp c v))
      (closure (fcomp c ((Tantibar c)^[n] v))) := by
  have hcont : Continuous ((Tantibar c)^[n]) :=
    (Submission.Obl.parabolic_characteristic_component_properties.continuous_tantibar c).iterate n
  intro w hw
  exact (map_mem_closure hcont hw (mapsTo_fcomp c hv n))

lemma fcomp_iterate_eq_of_mem {c v u : ℂ} (hv : v ∈ interior (filledJulia c)) (n : ℕ)
    (hu : u ∈ fcomp c v) : fcomp c ((Tantibar c)^[n] u) = fcomp c ((Tantibar c)^[n] v) :=
  fcomp_eq_of_mem (mapsTo_fcomp c hv n hu)

/-- The basin component in the frozen statements is the Fatou component of the critical
value. -/
lemma basin_component_eq_fcomp {c z : ℂ}
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    connectedComponentIn (interior {w : ℂ | Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w)
      atTop (𝓝 z)}) c = fcomp c c := by
  obtain ⟨U, hUeq, hcU, -⟩ :=
    Submission.parabolic_characteristic_component_properties c z hinj hfix hper hd hd2 ht
  have hU' : U = connectedComponentIn (interior
      (Submission.Obl.parabolic_characteristic_component_properties.basin
        (Submission.Obl.parabolic_characteristic_component_properties.returnMap c) z)) c := by
    simpa only [Submission.Obl.parabolic_characteristic_component_properties.basin_returnMap]
      using hUeq
  rw [← hUeq]
  exact Submission.Obl.parabolic_basin_jordan_boundary.basin_component_eq_filledJulia_component
    hU' hcU

end Submission.Obl.equator_fatou_free_points_accumulate
