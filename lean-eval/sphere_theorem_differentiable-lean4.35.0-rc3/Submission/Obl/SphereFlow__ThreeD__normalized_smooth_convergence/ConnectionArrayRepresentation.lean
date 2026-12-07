import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.LocalArrayBootstrap
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.HigherConnectionVariation
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.MetricArrayJets

/-! The induced connection on connection variations as a linear function of its coefficients. -/

open Set Filter Finset
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

noncomputable def connectionArraySymbols (n : ℕ) :
    (Fin n × (Fin n × Fin n) → ℝ) →ₗ[ℝ] (Fin n → Fin n → Fin n → ℝ) where
  toFun γ k i j := γ (i,(k,j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def connectionArrayEndomorphism (n : ℕ) :
    (Fin n × (Fin n × Fin n) → ℝ) →ₗ[ℝ] (Fin n → (Fin n × Fin n) → (Fin n × Fin n) → ℝ) where
  toFun γ := endomorphismConnection (fun i a b => γ (i,(a,b)))
  map_add' γ δ := by
    classical
    funext i p q
    simp only [endomorphismConnection, Pi.add_apply]
    split_ifs <;> ring
  map_smul' r γ := by
    classical
    funext i p q
    simp only [endomorphismConnection, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

noncomputable def connectionArrayBase (n : ℕ) :
    (Fin n × (Fin n × Fin n) → ℝ) →ₗ[ℝ]
      (Fin n → (Fin n × (Fin n × Fin n)) → (Fin n × (Fin n × Fin n)) → ℝ) :=
  jetConnectionLinear (connectionArrayEndomorphism n) (connectionArraySymbols n) 1

lemma endomorphismConnection_map {R S : Type*} [CommRing R] [CommRing S] [Algebra ℝ R] [Algebra ℝ S]
    (φ : R →ₐ[ℝ] S) {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : ι → κ → κ → R) (i : ι) (p q : κ × κ) :
    φ (endomorphismConnection A i p q) = endomorphismConnection (fun i a b => φ (A i a b)) i p q := by
  classical
  simp only [endomorphismConnection]
  split_ifs <;> simp only [map_sub, map_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (b : Module.Basis (Fin n) ℝ E) {a T : ℝ} {U K : Set E}

set_option maxHeartbeats 800000 in
theorem bounded_local_connection_jets_of_variation_power
    (ha : a < T) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (Γ : Fin n → Fin n → Fin n → LocAlg.smoothAlg (Ioo a T ×ˢ U))
    (hpower : ∀ k : ℕ, EndpointJet.PowerBound T K
      (fun t z => localArray (jetSection (fun i => LocAlg.dDer (isOpen_Ioo.prod hU) (0,b i))
        (jetConnection (endomorphismConnection (fun m a b => Γ a m b)) Γ 1) Γ
        (variationSection (LocAlg.dDer (isOpen_Ioo.prod hU) (1,0)) (fun m a b => Γ a m b)) k) (t,z))) :
    ∀ m : ℕ, EndpointJet.Bounded T K (fun t z => iteratedFDeriv ℝ m
      (fun y => connectionArraySymbols n (localArray (fun p => Γ p.2.1 p.1 p.2.2) (t,y))) z) := by
  let γ := fun p : Fin n × (Fin n × Fin n) => Γ p.2.1 p.1 p.2.2
  let A := jetConnection (endomorphismConnection (fun m a b => Γ a m b)) Γ 1
  have hAL (q : Ioo a T ×ˢ U) (i : Fin n) (p r : Fin n × (Fin n × Fin n)) :
      ScalarChart.evalAt _ q (A i p r) = connectionArrayBase n (localArray γ q) i p r := by
    let φ := ScalarChart.evalAt (Ioo a T ×ˢ U) q
    have hGe : (fun i j k => φ (Γ i j k)) = connectionArraySymbols n (localArray γ q) := by
      funext i j k
      exact (localArray_eval γ q (j,(i,k))).symm
    have hAe : (fun i s v => φ (endomorphismConnection (fun m a b => Γ a m b) i s v)) =
        connectionArrayEndomorphism n (localArray γ q) := by
      funext i s v
      rw [endomorphismConnection_map]
      change endomorphismConnection (fun m a b => φ (Γ a m b)) i s v =
        endomorphismConnection (fun m a b => localArray γ q (m,(a,b))) i s v
      congr 1
      funext m a b
      exact (localArray_eval γ q (m,(a,b))).symm
    have hh := jetConnection_map φ.toRingHom (endomorphismConnection (fun m a b => Γ a m b)) Γ 1 i p r
    change φ (A i p r) = jetConnection
      (fun i s v => φ (endomorphismConnection (fun m a b => Γ a m b) i s v))
      (fun i j k => φ (Γ i j k)) 1 i p r at hh
    rw [hAe,hGe] at hh
    exact hh
  have hGL (q : Ioo a T ×ˢ U) (i j k : Fin n) :
      ScalarChart.evalAt _ q (Γ i j k) = connectionArraySymbols n (localArray γ q) i j k :=
    (localArray_eval γ q (j,(i,k))).symm
  have hb := bounded_local_connection_jets b ha hU hK hKU γ A Γ (connectionArrayBase n)
    (connectionArraySymbols n) hAL hGL hpower
  have hc : ∀ᶠ t in 𝓝[<] T, ContDiffOn ℝ ∞ (fun z => localArray γ (t,z)) U := by
    filter_upwards [Ioo_mem_nhdsLT ha] with t ht
    exact (localArray_contDiffOn γ).comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz => ⟨ht,hz⟩)
  exact fun m => (hb m).linear_jets (connectionArraySymbols n).toContinuousLinearMap hU hKU hc m

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
