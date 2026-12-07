import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.LocalArrayCalculus

/-! Connection bounds from power bounds on covariant time derivatives in a local smooth algebra. -/

open Set Filter Finset
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {κ : Type} [Fintype κ] {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
    {a T : ℝ} {U K : Set E}

set_option maxHeartbeats 800000 in
theorem bounded_local_connection_jets
    (ha : a < T) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (γ : κ → LocAlg.smoothAlg (Ioo a T ×ˢ U))
    (A : Fin n → κ → κ → LocAlg.smoothAlg (Ioo a T ×ˢ U))
    (Γ : Fin n → Fin n → Fin n → LocAlg.smoothAlg (Ioo a T ×ˢ U))
    (AL : (κ → ℝ) →ₗ[ℝ] (Fin n → κ → κ → ℝ))
    (LGamma : (κ → ℝ) →ₗ[ℝ] (Fin n → Fin n → Fin n → ℝ))
    (hA : ∀ q : Ioo a T ×ˢ U, ∀ i p r,
      ScalarChart.evalAt _ q (A i p r) = AL (localArray γ q) i p r)
    (hΓ : ∀ q : Ioo a T ×ˢ U, ∀ i j k,
      ScalarChart.evalAt _ q (Γ i j k) = LGamma (localArray γ q) i j k)
    (hpower : ∀ k : ℕ, EndpointJet.PowerBound T K
      (fun t z => localArray (jetSection (fun i => LocAlg.dDer (U := Ioo a T ×ˢ U) (isOpen_Ioo.prod hU) (0,b i)) A Γ
        (fun p => LocAlg.dDer (U := Ioo a T ×ˢ U) (isOpen_Ioo.prod hU) (1,0) (γ p)) k) (t,z))) :
    ∀ m : ℕ, EndpointJet.Bounded T K
      (fun t z => iteratedFDeriv ℝ m (fun y => localArray γ (t,y)) z) := by
  let d := fun i => LocAlg.dDer (U := Ioo a T ×ˢ U) (isOpen_Ioo.prod hU) ((0:ℝ),b i)
  let dt := LocAlg.dDer (U := Ioo a T ×ˢ U) (isOpen_Ioo.prod hU) ((1:ℝ),(0:E))
  let q := fun k t z => localArray (jetSection d A Γ (fun p => dt (γ p)) k) (t,z)
  have hγc (t : ℝ) (ht : t ∈ Ioo a T) : ContDiffOn ℝ ∞ (fun z => localArray γ (t,z)) U :=
    (localArray_contDiffOn γ).comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz => ⟨ht,hz⟩)
  have hqc (k : ℕ) (t : ℝ) (ht : t ∈ Ioo a T) : ContDiffOn ℝ ∞ (q k t) U :=
    (localArray_contDiffOn _).comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz => ⟨ht,hz⟩)
  have hqt (m : ℕ) (z : E) (hz : z ∈ K) (t : ℝ) (ht : t ∈ Ioo a T) :
      HasDerivAt (fun s => iteratedFDeriv ℝ m (fun y => localArray γ (s,y)) z)
        (iteratedFDeriv ℝ m (q 0 t) z) t := by
    exact EndpointJet.hasDerivAt_spatialJet_of_time_derivative (isOpen_Ioo.prod hU)
      (localArray_contDiffOn γ) (fun p hp => localArray_time_derivative hU γ hp.1 hp.2)
      m ⟨ht,hKU hz⟩
  have hqd (k : ℕ) (t : ℝ) (ht : t ∈ Ioo a T) (z : E) (hz : z ∈ U)
      (i : Fin n) (p : JetIndex (Fin n) κ k) :
      fderiv ℝ (q k t) z (b i) p = q (k+1) t z (i,p) -
        ∑ r, jetConnection (AL (localArray γ (t,z))) (LGamma (localArray γ (t,z))) k i p r * q k t z r := by
    let w : Ioo a T ×ˢ U := ⟨(t,z),ht,hz⟩
    let φ := ScalarChart.evalAt (Ioo a T ×ˢ U) w
    have hAe : (fun i p r => φ (A i p r)) = AL (localArray γ (t,z)) := by
      funext i p r; exact hA w i p r
    have hΓe : (fun i j l => φ (Γ i j l)) = LGamma (localArray γ (t,z)) := by
      funext i j l; exact hΓ w i j l
    have hje (r : JetIndex (Fin n) κ k) :
        φ (jetConnection A Γ k i p r) =
          jetConnection (AL (localArray γ (t,z))) (LGamma (localArray γ (t,z))) k i p r := by
      have hh := jetConnection_map φ.toRingHom A Γ k i p r
      change φ (jetConnection A Γ k i p r) =
        jetConnection (fun i p r => φ (A i p r)) (fun i j l => φ (Γ i j l)) k i p r at hh
      rw [hAe, hΓe] at hh
      exact hh
    change fderiv ℝ (fun y => localArray (jetSection d A Γ (fun p => dt (γ p)) k) (t,y)) z (b i) p = _
    rw [localArray_space_derivative hU _ ht hz]
    change φ (d i (jetSection d A Γ (fun p => dt (γ p)) k p)) = _
    have he (r : JetIndex (Fin n) κ k) : q k t z r = φ (jetSection d A Γ (fun p => dt (γ p)) k r) :=
      localArray_eval _ w r
    have hn : q (k+1) t z (i,p) = φ (jetSection d A Γ (fun p => dt (γ p)) (k+1) (i,p)) :=
      localArray_eval _ w (i,p)
    rw [hn]
    simp only [jetSection, bundleD, map_add, map_sum, map_mul, hje, he]
    ring
  exact fun m => (bounded_connection_array_jets b AL LGamma (fun t z => localArray γ (t,z)) q
    ha hU hK hKU hγc hqc hqt hqd hpower m).1

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
