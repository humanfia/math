import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.EnergyEstimates

/-! Iterated covariant derivatives with their induced connections and metrics. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

/-- Add one coordinate index at each derivative order. -/
abbrev JetIndex (ι : Type u) (κ : Type u) : ℕ → Type u
  | 0 => κ
  | k+1 => ι × JetIndex ι κ k

scoped instance jetIndexFintype {ι : Type u} {κ : Type u} [Fintype ι] [Fintype κ] :
    (k : ℕ) → Fintype (JetIndex ι κ k)
  | 0 => inferInstanceAs (Fintype κ)
  | k+1 => @instFintypeProd ι (JetIndex ι κ k) _ (jetIndexFintype k)

scoped instance jetIndexDecidableEq {ι : Type u} {κ : Type u} [DecidableEq ι] [DecidableEq κ] :
    (k : ℕ) → DecidableEq (JetIndex ι κ k)
  | 0 => inferInstanceAs (DecidableEq κ)
  | k+1 => @instDecidableEqProd ι (JetIndex ι κ k) _ (jetIndexDecidableEq k)

theorem card_jetIndex {ι : Type u} {κ : Type u} [Fintype ι] [Fintype κ] (k : ℕ) :
    Fintype.card (JetIndex ι κ k) = Fintype.card ι ^ k * Fintype.card κ := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul]
  | succ k ih =>
    change Fintype.card (ι × JetIndex ι κ k) = _
    rw [Fintype.card_prod, ih, pow_succ]
    ring

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι : Type u} {κ : Type u} [Fintype ι] [Fintype κ]

noncomputable def jetConnection (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) :
    (k : ℕ) → ι → JetIndex ι κ k → JetIndex ι κ k → R
  | 0 => A
  | k+1 => prolongedConnection (jetConnection A Γ k) Γ

def jetMetric (P : ι → ι → R) (G : κ → κ → R) :
    (k : ℕ) → JetIndex ι κ k → JetIndex ι κ k → R
  | 0 => G
  | k+1 => prolongedMetric P (jetMetric P G k)

noncomputable def jetSection (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R)
    (Γ : ι → ι → ι → R) (u : κ → R) : (k : ℕ) → JetIndex ι κ k → R
  | 0 => u
  | k+1 => fun p => bundleD d (jetConnection A Γ k) p.1 (jetSection d A Γ u k) p.2

noncomputable def jetSquare (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R)
    (Γ : ι → ι → ι → R) (P : ι → ι → R) (G : κ → κ → R) (u : κ → R) (k : ℕ) : R :=
  bundlePair (jetMetric P G k) (jetSection d A Γ u k) (jetSection d A Γ u k)

theorem jetMetric_symm (P : ι → ι → R) (G : κ → κ → R)
    (hP : ∀ i j, P i j = P j i) (hG : ∀ a b, G a b = G b a) :
    ∀ k p q, jetMetric P G k p q = jetMetric P G k q p := by
  intro k
  induction k with
  | zero => exact hG
  | succ k ih => exact prolongedMetric_symm P hP _ ih

theorem jetMetric_compatible (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (P : ι → ι → R) (G : κ → κ → R)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (hG : ∀ m a b, d m (G a b) = ∑ c, (A m c a * G c b + G a c * A m c b)) :
    ∀ k m p q, d m (jetMetric P G k p q) = ∑ r,
      (jetConnection A Γ k m r p * jetMetric P G k r q +
        jetMetric P G k p r * jetConnection A Γ k m r q) := by
  intro k
  induction k with
  | zero => exact hG
  | succ k ih => exact prolongedMetric_compatible d _ Γ P hP _ ih

theorem jetMetric_eval_identity [DecidableEq ι] [DecidableEq κ]
    (φ : R →ₐ[ℝ] ℝ) (P : ι → ι → R) (G : κ → κ → R)
    (hP : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    (hG : ∀ a b, φ (G a b) = if a = b then 1 else 0) :
    ∀ k p q, φ (jetMetric P G k p q) = if p = q then 1 else 0 := by
  intro k
  induction k with
  | zero => exact hG
  | succ k ih => exact prolongedMetric_eval_identity φ P _ hP ih

theorem jetSquare_eval [DecidableEq ι] [DecidableEq κ]
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R)
    (Γ : ι → ι → ι → R) (P : ι → ι → R) (G : κ → κ → R) (u : κ → R)
    (φ : R →ₐ[ℝ] ℝ)
    (hP : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    (hG : ∀ a b, φ (G a b) = if a = b then 1 else 0) (k : ℕ) :
    φ (jetSquare d A Γ P G u k) = arraySqNorm (φ ∘ jetSection d A Γ u k) :=
  bundleNorm_eval_identity φ _ (jetMetric_eval_identity φ P G hP hG k) _

theorem jetSquare_succ_eval [DecidableEq ι] [DecidableEq κ]
    (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R)
    (Γ : ι → ι → ι → R) (P : ι → ι → R) (G : κ → κ → R) (u : κ → R)
    (φ : R →ₐ[ℝ] ℝ)
    (hP : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    (hG : ∀ a b, φ (G a b) = if a = b then 1 else 0) (k : ℕ) :
    φ (jetSquare d A Γ P G u (k+1)) =
      ∑ i, arraySqNorm (fun a => φ (bundleD d (jetConnection A Γ k) i
        (jetSection d A Γ u k) a)) := by
  rw [jetSquare_eval d A Γ P G u φ hP hG]
  change (∑ p : ι × JetIndex ι κ k, _) = _
  simp only [Fintype.sum_prod_type, arraySqNorm, Function.comp_def, jetSection]

/-- The reaction of each covariant derivative, before expanding lower-order terms. -/
noncomputable def jetReaction (d : ι → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (P : ι → ι → R) (u : κ → R)
    (k : ℕ) (a : JetIndex ι κ k) : R :=
  dt (jetSection d A Γ u k a) -
    bundleLap d (jetConnection A Γ k) Γ P (jetSection d A Γ u k) a

theorem jetReaction_succ
    (d : ι → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (hΓ : ∀ k i j, Γ k i j = Γ k j i) (P : ι → ι → R)
    (hPs : ∀ i j, P i j = P j i)
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (u : κ → R) (k : ℕ) (m : ι) (a : JetIndex ι κ k) :
    let Ak := jetConnection A Γ k
    let uk := jetSection d A Γ u k
    jetReaction d dt A Γ P u (k+1) (m,a) =
      bundleD d Ak m (jetReaction d dt A Γ P u k) a + (∑ b, dt (Ak m a b) * uk b) -
        ∑ i, ∑ j, P i j *
          (2 * (∑ b, bundleCurvature d Ak i m a b * bundleD d Ak j uk b) -
            (∑ l, baseCurvature d Γ l i m j * bundleD d Ak l uk a) +
            ∑ b, bundleEnd2D d Ak Γ i (bundleCurvature d Ak) j m a b * uk b) := by
  dsimp only
  have hf : (fun a => dt (jetSection d A Γ u k a)) =
      bundleLap d (jetConnection A Γ k) Γ P (jetSection d A Γ u k) +
        jetReaction d dt A Γ P u k := by
    funext a
    simp only [jetReaction, Pi.add_apply]
    ring
  change dt (bundleD d (jetConnection A Γ k) m (jetSection d A Γ u k) a) -
    bundleLap d (prolongedConnection (jetConnection A Γ k) Γ) Γ P
      (Function.uncurry (fun i => bundleD d (jetConnection A Γ k) i (jetSection d A Γ u k)))
      (m,a) = _
  rw [bundleLap_prolonged]
  exact bundle_gradient_evolution d dt hd hdt (jetConnection A Γ k) Γ hΓ P hPs hP
    (jetSection d A Γ u k) (jetReaction d dt A Γ P u k) hf m a

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
