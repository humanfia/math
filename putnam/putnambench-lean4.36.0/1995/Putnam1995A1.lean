import Mathlib

/--
Let $S$ be a set of real numbers which is closed under multiplication (that is, if $a$ and $b$ are in $S$, then so is $ab$). Let $T$ and $U$ be disjoint subsets of $S$ whose union is $S$. Given that the product of any {\em three} (not necessarily distinct) elements of $T$ is in $T$ and that the product of any three elements of $U$ is in $U$, show that at least one of the two subsets $T,U$ is closed under multiplication.
-/
theorem putnam_1995_a1
(S : Set ℝ)
(hS : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
(T U : Set ℝ)
(hsub : T ⊆ S ∧ U ⊆ S)
(hunion : T ∪ U = S)
(hdisj : T ∩ U = ∅)
(hT3 : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a * b * c ∈ T)
(hU3 : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, a * b * c ∈ U)
: (∀ a ∈ T, ∀ b ∈ T, a * b ∈ T) ∨ (∀ a ∈ U, ∀ b ∈ U, a * b ∈ U) :=
by
  classical
  by_cases hTclosed : ∀ a ∈ T, ∀ b ∈ T, a * b ∈ T
  · exact Or.inl hTclosed
  · right
    push_neg at hTclosed
    rcases hTclosed with ⟨c, hcT, d, hdT, hcd_not_T⟩
    have hcdS : c * d ∈ S := hS c (hsub.1 hcT) d (hsub.1 hdT)
    have hcdU : c * d ∈ U := by
      rcases (show c * d ∈ T ∪ U by simpa [hunion] using hcdS) with hcdT | hcdU
      · contradiction
      · exact hcdU
    intro a haU b hbU
    by_contra hab_not_U
    have habS : a * b ∈ S := hS a (hsub.2 haU) b (hsub.2 hbU)
    have habT : a * b ∈ T := by
      rcases (show a * b ∈ T ∪ U by simpa [hunion] using habS) with habT | habU
      · exact habT
      · contradiction
    have hprodT : c * d * (a * b) ∈ T := hT3 c hcT d hdT (a * b) habT
    have hboth : c * d * (a * b) ∈ T ∩ U := by
      exact ⟨hprodT, by simpa [mul_assoc] using hU3 (c * d) hcdU a haU b hbU⟩
    rw [hdisj] at hboth
    exact hboth.elim
