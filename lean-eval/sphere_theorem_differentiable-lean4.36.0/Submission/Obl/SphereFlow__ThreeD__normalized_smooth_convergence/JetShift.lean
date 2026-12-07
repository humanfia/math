import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.IteratedCovariant

/-! Identifying derivatives of a derivative tensor with higher derivatives. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {ι κ : Type u}

def jetIndexShift (k : ℕ) : (l : ℕ) →
    JetIndex ι (JetIndex ι κ k) l ≃ JetIndex ι κ (k+l)
  | 0 => Equiv.refl _
  | l+1 => Equiv.prodCongr (Equiv.refl ι) (jetIndexShift k l)

variable {R : Type*} [CommRing R] [Algebra ℝ R] [Fintype ι] [Fintype κ]

theorem jetMetric_shift (P : ι → ι → R) (G : κ → κ → R) (k : ℕ) :
    ∀ l p q, jetMetric P (jetMetric P G k) l p q =
      jetMetric P G (k+l) (jetIndexShift (ι := ι) (κ := κ) k l p) (jetIndexShift (ι := ι) (κ := κ) k l q) := by
  intro l
  induction l with
  | zero => intro p q; rfl
  | succ l ih =>
    intro p q
    exact congrArg (P p.1 q.1 * ·) (ih p.2 q.2)

theorem jetConnection_shift (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (k : ℕ) :
    ∀ l m p q, jetConnection (jetConnection A Γ k) Γ l m p q =
      jetConnection A Γ (k+l) m (jetIndexShift (ι := ι) (κ := κ) k l p) (jetIndexShift (ι := ι) (κ := κ) k l q) := by
  intro l
  induction l with
  | zero => intro m p q; rfl
  | succ l ih =>
    intro m ⟨i,p⟩ ⟨j,q⟩
    classical
    have hs (i : ι) (p : JetIndex ι (JetIndex ι κ k) l) :
        jetIndexShift (ι := ι) (κ := κ) k (l+1) (i,p) = (i,jetIndexShift (ι := ι) (κ := κ) k l p) := rfl
    rw [hs, hs]
    simp only [jetConnection, prolongedConnection, ih,
      (jetIndexShift (ι := ι) (κ := κ) k l).injective.eq_iff]
    rfl

theorem bundleD_reindex {α β : Type u} [Fintype α] [Fintype β]
    (d : ι → Derivation ℝ R R) (A : ι → α → α → R) (B : ι → β → β → R)
    (e : α ≃ β) (hA : ∀ i a b, A i a b = B i (e a) (e b))
    (u : α → R) (v : β → R) (hu : ∀ a, u a = v (e a)) (i : ι) (a : α) :
    bundleD d A i u a = bundleD d B i v (e a) := by
  simp only [bundleD, hu, hA]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem jetSection_shift (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (u : κ → R) (k : ℕ) :
    ∀ l p, jetSection d (jetConnection A Γ k) Γ (jetSection d A Γ u k) l p =
      jetSection d A Γ u (k+l) (jetIndexShift (ι := ι) (κ := κ) k l p) := by
  intro l
  induction l with
  | zero => intro p; rfl
  | succ l ih =>
    intro p
    exact bundleD_reindex d _ _ (jetIndexShift (ι := ι) (κ := κ) k l) (jetConnection_shift A Γ k l)
      _ _ ih p.1 p.2

theorem jetSquare_shift (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (P : ι → ι → R) (G : κ → κ → R) (u : κ → R) (k l : ℕ) :
    jetSquare d (jetConnection A Γ k) Γ P (jetMetric P G k) (jetSection d A Γ u k) l =
      jetSquare d A Γ P G u (k+l) := by
  simp only [jetSquare, bundlePair, jetMetric_shift, jetSection_shift]
  exact Fintype.sum_equiv (jetIndexShift (ι := ι) (κ := κ) k l) _ _ (fun a =>
    Fintype.sum_equiv (jetIndexShift (ι := ι) (κ := κ) k l) _ _ (fun b => rfl))

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
