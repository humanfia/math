import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CoordinateArrayCalculus

/-! A coordinate-array interface to the connection-jet bootstrap. -/

open Finset Set Filter
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ : Type} [Fintype ι] [Fintype κ]

lemma jetConnection_add (A B : ι → κ → κ → R) (Γ Δ : ι → ι → ι → R) (k : ℕ) :
    jetConnection (A+B) (Γ+Δ) k = jetConnection A Γ k + jetConnection B Δ k := by
  classical
  induction k with
  | zero => rfl
  | succ k ih =>
    change prolongedConnection (jetConnection (A+B) (Γ+Δ) k) (Γ+Δ) =
      prolongedConnection (jetConnection A Γ k) Γ +
        prolongedConnection (jetConnection B Δ k) Δ
    rw [ih]
    ext i p q
    simp only [Pi.add_apply, prolongedConnection]
    split_ifs <;> ring

lemma jetConnection_smul (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (r : ℝ) (k : ℕ) :
    jetConnection (r • A) (r • Γ) k = r • jetConnection A Γ k := by
  classical
  induction k with
  | zero => rfl
  | succ k ih =>
    change prolongedConnection (jetConnection (r • A) (r • Γ) k) (r • Γ) =
      r • prolongedConnection (jetConnection A Γ k) Γ
    rw [ih]
    ext i p q
    simp only [Pi.smul_apply, prolongedConnection]
    split_ifs <;> simp only [smul_sub, smul_zero]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

noncomputable def jetConnectionLinear
    (A : W →ₗ[ℝ] (ι → κ → κ → ℝ)) (Γ : W →ₗ[ℝ] (ι → ι → ι → ℝ)) (k : ℕ) :
    W →ₗ[ℝ] (ι → JetIndex ι κ k → JetIndex ι κ k → ℝ) where
  toFun w := jetConnection (A w) (Γ w) k
  map_add' u v := by rw [map_add, map_add, jetConnection_add]
  map_smul' r w := by rw [map_smul, map_smul, jetConnection_smul]; rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E)

abbrev CoordinateJetSpace (n : ℕ) (κ : Type) (k : ℕ) := JetIndex (Fin n) κ k → ℝ

noncomputable def coordinateJetDerivative (k : ℕ) :
    CoordinateJetSpace n κ (k+1) →L[ℝ] (E →L[ℝ] CoordinateJetSpace n κ k) :=
  coordinateArrayDerivative b

lemma coordinateJetDerivative_apply_basis (k : ℕ) (v : CoordinateJetSpace n κ (k+1))
    (i : Fin n) (p : JetIndex (Fin n) κ k) : coordinateJetDerivative b k v (b i) p = v (i,p) :=
  coordinateArrayDerivative_apply_basis b v i p

theorem bounded_connection_array_jets
    (A : (κ → ℝ) →ₗ[ℝ] (Fin n → κ → κ → ℝ))
    (G : (κ → ℝ) →ₗ[ℝ] (Fin n → Fin n → Fin n → ℝ))
    (Γ : ℝ → E → (κ → ℝ)) (q : ∀ k, ℝ → E → CoordinateJetSpace n κ k)
    {a T : ℝ} {U K : Set E} (ha : a < T) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hΓc : ∀ t ∈ Ioo a T, ContDiffOn ℝ ∞ (Γ t) U)
    (hqc : ∀ k, ∀ t ∈ Ioo a T, ContDiffOn ℝ ∞ (q k t) U)
    (hqt : ∀ m : ℕ, ∀ x ∈ K, ∀ t ∈ Ioo a T,
      HasDerivAt (fun s => iteratedFDeriv ℝ m (Γ s) x)
        (iteratedFDeriv ℝ m (q 0 t) x) t)
    (hqd : ∀ k, ∀ t ∈ Ioo a T, ∀ x ∈ U, ∀ i p,
      fderiv ℝ (q k t) x (b i) p = q (k+1) t x (i,p) -
        ∑ r, jetConnection (A (Γ t x)) (G (Γ t x)) k i p r * q k t x r)
    (hq : ∀ k, EndpointJet.PowerBound T K (q k)) :
    ∀ m : ℕ, EndpointJet.Bounded T K (fun t x => iteratedFDeriv ℝ m (Γ t) x) ∧
      ∀ k, EndpointJet.PowerBound T K (fun t x => iteratedFDeriv ℝ m (q k t) x) := by
  apply EndpointJet.bounded_connection_jets_of_covariant_time_derivative
    (fun k => coordinateJetDerivative b k)
    (fun k => coordinateConnectionCorrection b (jetConnectionLinear A G k)) Γ q ha hU hK hKU
    hΓc hqc hqt
  · intro k t ht x hx
    exact array_fderiv_eq_of_basis b (jetConnectionLinear A G k) (q k t) x (Γ t x)
      (fun p => q (k+1) t x p) (hqd k t ht x hx)
  · exact hq

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
