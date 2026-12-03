import Mathlib

namespace Submission.Obl.hs304_factorial_rank_one_colimit

variable {M N P : Type} [AddCommGroup M] [Module ℤ M]
  [AddCommGroup N] [Module ℤ N] [AddCommGroup P] [Module ℤ P]

/-- The composite of `n` successive structure maps, starting at stage `i`. -/
def transition (a : ℕ → M →ₗ[ℤ] M) (i : ℕ) : ℕ → M →ₗ[ℤ] M
  | 0 => LinearMap.id
  | n + 1 => (a (i + n)).comp (transition a i n)

lemma compatible_transition (a : ℕ → M →ₗ[ℤ] M) (g : ℕ → M →ₗ[ℤ] P)
    (hg : ∀ k, (g (k + 1)).comp (a k) = g k) (i n : ℕ) :
    (g (i + n)).comp (transition a i n) = g i := by
  induction n with
  | zero => simp [transition]
  | succ n ih =>
    change (g ((i + n) + 1)).comp ((a (i + n)).comp (transition a i n)) = g i
    rw [← LinearMap.comp_assoc, hg, ih]

/-- An injective compatible cocone whose images cover the target is the sequential colimit. -/
lemma equiv_of_injective_cover (a : ℕ → M →ₗ[ℤ] M) (j : ℕ → M →ₗ[ℤ] N)
    (hj : ∀ k, (j (k + 1)).comp (a k) = j k)
    (hN : ∀ (Q : Type) [AddCommGroup Q] [Module ℤ Q] (g : ℕ → M →ₗ[ℤ] Q),
      (∀ k, (g (k + 1)).comp (a k) = g k) →
        ∃! L : N →ₗ[ℤ] Q, ∀ k, L.comp (j k) = g k)
    (g : ℕ → M →ₗ[ℤ] P) (hg : ∀ k, (g (k + 1)).comp (a k) = g k)
    (hinj : ∀ k, Function.Injective (g k)) (hcover : ∀ y, ∃ k x, g k x = y) :
    ∃ E : N ≃ₗ[ℤ] P, ∀ k, E.toLinearMap.comp (j k) = g k := by
  let f : ∀ i j : ℕ, i ≤ j → M →ₗ[ℤ] M := fun i j _ => transition a i (j - i)
  let D := Module.DirectLimit (fun _ : ℕ => M) f
  let : Module ℤ D := Module.DirectLimit.module (fun _ : ℕ => M) f
  let ι : ℕ → M →ₗ[ℤ] D := Module.DirectLimit.of ℤ ℕ (fun _ : ℕ => M) f
  have hι : ∀ k, (ι (k + 1)).comp (a k) = ι k := by
    intro k
    ext x
    change Module.DirectLimit.of ℤ ℕ (fun _ : ℕ => M) f (k + 1) (a k x) = _
    have hstep : f k (k + 1) (Nat.le_succ k) = a k := by
      simp [f, transition]
    rw [← hstep]
    exact Module.DirectLimit.of_f (hij := Nat.le_succ k)
  have hext (q : ℕ → M →ₗ[ℤ] P) (hq : ∀ k, (q (k + 1)).comp (a k) = q k)
      (i j : ℕ) (h : i ≤ j) (x : M) : q j (f i j h x) = q i x := by
    have ht := LinearMap.congr_fun (compatible_transition a q hq i (j - i)) x
    simpa only [Nat.add_sub_of_le h, LinearMap.comp_apply] using ht
  let G : D →ₗ[ℤ] P := Module.DirectLimit.lift ℤ ℕ (fun _ : ℕ => M) f g (hext g hg)
  have hG : Function.Bijective G := by
    refine ⟨Module.DirectLimit.lift_injective g (hext g hg) hinj, ?_⟩
    intro y
    obtain ⟨k, x, rfl⟩ := hcover y
    exact ⟨ι k x, Module.DirectLimit.lift_of g (hext g hg) x⟩
  obtain ⟨F, hF, hFuniq⟩ := hN D ι hι
  have hjext (i k : ℕ) (h : i ≤ k) (x : M) : j k (f i k h x) = j i x := by
    have ht := LinearMap.congr_fun (compatible_transition a j hj i (k - i)) x
    simpa only [Nat.add_sub_of_le h, LinearMap.comp_apply] using ht
  let H : D →ₗ[ℤ] N := Module.DirectLimit.lift ℤ ℕ (fun _ : ℕ => M) f j hjext
  have hHF : H.comp F = LinearMap.id := by
    obtain ⟨L, hL, hLuniq⟩ := hN N j hj
    apply (hLuniq _ ?_).trans (hLuniq _ ?_).symm
    · intro k
      rw [LinearMap.comp_assoc, hF]
      ext x
      exact Module.DirectLimit.lift_of j hjext x
    · intro k
      simp
  have hFH : F.comp H = LinearMap.id := by
    apply Module.DirectLimit.hom_ext
    intro k
    ext x
    change F (H (ι k x)) = ι k x
    rw [Module.DirectLimit.lift_of]
    exact LinearMap.congr_fun (hF k) x
  let E₁ : N ≃ₗ[ℤ] D := LinearEquiv.ofLinearMap F H hFH hHF
  let E₂ : D ≃ₗ[ℤ] P := LinearEquiv.ofBijective G hG
  refine ⟨E₁.trans E₂, ?_⟩
  intro k
  ext x
  change G (F (j k x)) = g k x
  change G ((F.comp (j k)) x) = g k x
  rw [hF]
  exact Module.DirectLimit.lift_of g (hext g hg) x

end Submission.Obl.hs304_factorial_rank_one_colimit
