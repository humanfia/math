import Submission.Lib.MonopoleCurve
import Submission.Obl.Weinstein__framedPrimitivePairing.FramedEnergy
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Extracting finitely many tubes from subsequential convergence of representatives -/

noncomputable section

namespace Submission.Obl.Weinstein__gradedMonopoleTubeCompactness

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleCurve
open Submission.Obl.Weinstein__framedPrimitivePairing (continuous_frame_component)
open Set Filter Metric TopologicalSpace
open scoped Manifold ContDiff Topology

/-- Each member of a family over nearby parameters has an observable and a point of
the coefficient space. If every sequence admits convergent representatives preserving
the observable, then finitely many prescribed open sets cover all nearby observables. -/
theorem finite_cover_of_convergent_representatives
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {ι Y : Type*} {W : ℝ → Type*} {r : ℝ} (center : ι → X)
    (field : (s : ℝ) → W s → X) (value : (s : ℝ) → W s → Y)
    (compactness : ∀ (s : ℕ → ℝ), Tendsto s atTop (𝓝 r) → ∀ w : (n : ℕ) → W (s n),
      ∃ (k : ℕ → ℕ) (_ : StrictMono k) (v : (n : ℕ) → W (s (k n))) (i : ι),
        Tendsto (fun n => field _ (v n)) atTop (𝓝 (center i)) ∧
          ∀ n, value _ (v n) = value _ (w (k n)))
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, center i ∈ U i) :
    ∃ F : Finset ι, ∀ᶠ s in 𝓝 r, ∀ w : W s,
      ∃ i ∈ F, ∃ v : W s, field s v ∈ U i ∧ value s v = value s w := by
  classical
  obtain ⟨J,hJ,hcover⟩ := eq_open_union_countable U ho
  let : Encodable J := hJ.toEncodable
  let F (n : ℕ) : Finset ι := (((Finset.range (n+1)).preimage
    (Encodable.encode : J → ℕ) Encodable.encode_injective.injOn).image Subtype.val)
  by_contra h
  have bad (n : ℕ) : ∃ s : ℝ, dist s r < 1/((n:ℝ)+1) ∧ ∃ w : W s,
      ∀ i ∈ F n, ∀ v : W s, field s v ∈ U i → value s v ≠ value s w := by
    by_contra! hn
    refine h ⟨F n, ?_⟩
    filter_upwards [ball_mem_nhds r (show 0 < 1/((n:ℝ)+1) by positivity)] with s hs
    exact hn s hs
  choose s hs w hw using bad
  obtain ⟨k,hk,v,i,hv,he⟩ := compactness s
    (tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hs n).le) tendsto_one_div_add_atTop_nhds_zero_nat)) w
  have hm : center i ∈ ⋃ j ∈ J, U j := hcover.symm ▸ mem_iUnion.mpr ⟨i,hc i⟩
  obtain ⟨j,hj,hmem⟩ := mem_iUnion₂.mp hm
  let b : J := ⟨j,hj⟩
  have hfin : ∀ᶠ n in atTop, j ∈ F (k n) := by
    filter_upwards [hk.tendsto_atTop.eventually (eventually_ge_atTop (Encodable.encode b))] with n hn
    exact Finset.mem_image.mpr ⟨b,Finset.mem_preimage.mpr (Finset.mem_range.mpr (by omega)),rfl⟩
  obtain ⟨n,hn,hn'⟩ := (hfin.and (hv.eventually ((ho j).mem_nhds hmem))).exists
  exact hw (k n) j hn (v n) hn' (he n)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- Continuous coefficients of a solution in the fixed global frame. -/
def fieldMap (u : Configuration I M) (hu : Continuous u.spinor) :
    C(M,(Fin 3 → ℝ) × Spinor) :=
  ⟨fun x => (g.frame.components u.potential x, u.spinor x),
   (continuous_pi (continuous_frame_component g u.potential)).prodMk hu⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem inTube_iff {u w : Configuration I M} (hu : Continuous u.spinor)
    (hw : Continuous w.spinor) {δ : ℝ} (hδ : 0 < δ) :
    InTube g.frame u w δ ↔ fieldMap g w hw ∈ ball (fieldMap g u hu) δ := by
  rw [mem_ball, ContinuousMap.dist_lt_iff hδ]
  change _ ↔ ∀ x, dist (g.frame.components w.potential x, w.spinor x)
    (g.frame.components u.potential x, u.spinor x) < δ
  simp only [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_lt_iff, InTube]

/-- The center of a limit tube only needs to be irreducible. Its grading can
change when the endpoint Hessian has kernel. -/
abbrev Fiber (h : OneForm I (M := M)) (r : ℝ) := {u // IrreducibleAt g h r u}

abbrev GradedFiber (h : OneForm I (M := M)) (d : ℤ) (r : ℝ) :=
  {u : Configuration I M // IrreducibleAt g h r u ∧ HasGrading g r u d}

theorem finite_tubes_of_subsequences (h : OneForm I (M := M)) (d : ℤ) (r : ℝ)
    (comp : ∀ (s : ℕ → ℝ), Tendsto s atTop (𝓝 r) →
      ∀ w : (n : ℕ) → GradedFiber g h d (s n),
      ∃ (k : ℕ → ℕ) (_ : StrictMono k) (v : (n : ℕ) → GradedFiber g h d (s (k n)))
        (u : Fiber g h r), Tendsto (fun n => fieldMap g (v n).1 (v n).2.1.1.1.continuous)
          atTop (𝓝 (fieldMap g u.1 u.2.1.1.continuous)) ∧
          ∀ n, criticalValue g h (s (k n)) (v n).1 = criticalValue g h (s (k n)) (w (k n)).1)
    (ρ : Fiber g h r → ℝ) (hρ : ∀ u, 0 < ρ u) :
    ∃ F : Finset (Fiber g h r), ∀ᶠ s in 𝓝 r, ∀ w, IrreducibleAt g h s w →
      HasGrading g s w d → ∃ u ∈ F, ∃ v, IrreducibleAt g h s v ∧ HasGrading g s v d ∧
        InTube g.frame u.1 v (ρ u) ∧ criticalValue g h s v = criticalValue g h s w := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let center (u : Fiber g h r) := fieldMap g u.1 u.2.1.1.continuous
  let field (s : ℝ) (w : GradedFiber g h d s) := fieldMap g w.1 w.2.1.1.1.continuous
  let val (s : ℝ) (w : GradedFiber g h d s) := criticalValue g h s w.1
  obtain ⟨F,hF⟩ := finite_cover_of_convergent_representatives center field val comp
    (fun u => ball (center u) (ρ u)) (fun _ => isOpen_ball) (fun u => mem_ball_self (hρ u))
  refine ⟨F,?_⟩
  filter_upwards [hF] with s hs w hw hd
  obtain ⟨u,hu,v,hv,he⟩ := hs ⟨w,hw,hd⟩
  exact ⟨u,hu,v.1,v.2.1,v.2.2,(inTube_iff g _ _ (hρ u)).mpr hv,he⟩

end Submission.Obl.Weinstein__gradedMonopoleTubeCompactness
