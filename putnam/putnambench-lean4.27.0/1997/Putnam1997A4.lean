import Mathlib

open Filter Topology

/--
Let $G$ be a group with identity $e$ and $\phi:G\rightarrow G$ a function such that \[\phi(g_1)\phi(g_2)\phi(g_3)=\phi(h_1)\phi(h_2)\phi(h_3)\] whenever $g_1g_2g_3=e=h_1h_2h_3$. Prove that there exists an element $a\in G$ such that $\psi(x)=a\phi(x)$ is a homomorphism (i.e. $\psi(xy)=\psi(x)\psi(y)$ for all $x,y\in G$).
-/
theorem putnam_1997_a4
(G : Type*)
[Group G]
(φ : G → G)
(hφ : ∀ g1 g2 g3 h1 h2 h3 : G, (g1 * g2 * g3 = 1 ∧ h1 * h2 * h3 = 1) → φ g1 * φ g2 * φ g3 = φ h1 * φ h2 * φ h3)
: ∃ a : G, let ψ := fun g => a * φ g; ∀ x y : G, ψ (x * y) = ψ x * ψ y :=
by
  let b : G := φ 1
  have hcomm : ∀ t : G, b * φ t = φ t * b := by
    intro t
    have h := hφ 1 t t⁻¹ t 1 t⁻¹ ⟨by simp, by simp⟩
    simpa [b] using (mul_right_cancel h)
  have hmul : ∀ x y : G, φ x * φ y = b * φ (x * y) := by
    intro x y
    have h := hφ x y (x * y)⁻¹ 1 (x * y) (x * y)⁻¹
      ⟨by group, by group⟩
    simpa [b] using (mul_right_cancel h)
  refine ⟨b⁻¹, ?_⟩
  change ∀ x y : G, b⁻¹ * φ (x * y) = (b⁻¹ * φ x) * (b⁻¹ * φ y)
  intro x y
  have hxy : φ (x * y) = b⁻¹ * (φ x * φ y) := by
    rw [hmul x y]
    simp
  have hinvcomm : b⁻¹ * φ x = φ x * b⁻¹ := by
    calc
      b⁻¹ * φ x = b⁻¹ * (φ x * b) * b⁻¹ := by group
      _ = b⁻¹ * (b * φ x) * b⁻¹ := by rw [hcomm x]
      _ = φ x * b⁻¹ := by group
  calc
    b⁻¹ * φ (x * y) = b⁻¹ * (b⁻¹ * (φ x * φ y)) := by rw [hxy]
    _ = b⁻¹ * ((b⁻¹ * φ x) * φ y) := by simp [mul_assoc]
    _ = b⁻¹ * ((φ x * b⁻¹) * φ y) := by rw [hinvcomm]
    _ = (b⁻¹ * φ x) * (b⁻¹ * φ y) := by simp [mul_assoc]
