import Mathlib

open RingHom Set Nat Filter Topology

/--
Let $G$ be a group and $H$ be a subgroup of $G$ with $h$ elements. Suppose that $G$ contains some element $a$ such that $(xa)^3 = 1$ for all $x \in H$ (here $1$ represents the identity element of $G$). Let $P$ be the subset of $G$ containing all products of the form $x_1 a x_2 a \cdots x_n a$ with $n \ge 1$ and $x_i \in H$ for all $i \in \{1, 2, \dots, n\}$. Prove that $P$ is a finite set and contains no more than $3h^2$ elements.
-/
theorem putnam_1977_b6
{G : Type*}
[Group G]
(H : Subgroup G)
[Finite H]
(h : ℕ)
(h_def : h = Nat.card H)
(a : G)
(ha : ∀ x : H, (x*a)^3 = 1)
(P : Set G)
(hP : P = {g : G | ∃ xs : List H, (xs.length ≥ 1) ∧ g = (List.map (fun h : H => h*a) xs).prod})
: (Finite P) ∧ (P.ncard ≤ 3*h^2) :=
by
  let A : Set G := {g : G | ∃ x y : H, g = (x : G) * a * (y : G)}
  let B : Set G := {g : G | ∃ x y : H, g = (x : G) * a^2 * (y : G)}
  let C : Set G := {g : G | ∃ x y : H, g = (x : G) * a^2 * (y : G) * a}
  let U : Set G := A ∪ (B ∪ C)
  have ha1 : a^3 = 1 := by
    simpa using ha (1 : H)
  have ha_mul : a * a^2 = 1 := by
    simpa [pow_three, pow_two, mul_assoc] using ha1
  have ha_inv : a⁻¹ = a^2 := by
    exact (eq_inv_of_mul_eq_one_right ha_mul).symm
  have haxa : ∀ x : H, a * (x : G) * a = (x : G)⁻¹ * a^2 * (x : G)⁻¹ := by
    intro x
    have hxmul : ((x : G) * a * (x : G) * a * (x : G)) * a = 1 := by
      simpa [pow_three, pow_two, mul_assoc] using ha x
    have hxpre : (x : G) * a * (x : G) * a * (x : G) = a⁻¹ := by
      exact (inv_eq_of_mul_eq_one_left hxmul).symm
    calc
      a * (x : G) * a
          = (x : G)⁻¹ * ((x : G) * a * (x : G) * a * (x : G)) * (x : G)⁻¹ := by
              group
      _ = (x : G)⁻¹ * a⁻¹ * (x : G)⁻¹ := by rw [hxpre]
      _ = (x : G)⁻¹ * a^2 * (x : G)⁻¹ := by rw [ha_inv]
  have ha2xa2 : ∀ x : H, a^2 * (x : G) * a^2 = (x : G)⁻¹ * a * (x : G)⁻¹ := by
    intro x
    have hxmul : (((x : H)⁻¹ : H) : G) * a * (((x : H)⁻¹ : H) : G) *
        a * (((x : H)⁻¹ : H) : G) * a = 1 := by
      simpa [pow_three, pow_two, mul_assoc] using ha ((x : H)⁻¹)
    have hxpre : ((x : G)⁻¹) * a * ((x : G)⁻¹) * a * ((x : G)⁻¹) = a^2 := by
      have hxpre' : (((x : H)⁻¹ : H) : G) * a * (((x : H)⁻¹ : H) : G) *
          a * (((x : H)⁻¹ : H) : G) = a⁻¹ := by
        exact (inv_eq_of_mul_eq_one_left hxmul).symm
      simpa [ha_inv] using hxpre'
    calc
      a^2 * (x : G) * a^2
          = ((x : G)⁻¹ * a * (x : G)⁻¹ * a * (x : G)⁻¹) * (x : G) * a^2 := by
              rw [hxpre]
      _ = (x : G)⁻¹ * a * (x : G)⁻¹ * (a * a^2) := by
              group
      _ = (x : G)⁻¹ * a * (x : G)⁻¹ := by
              rw [ha_mul]
              group
  have hU_mul : ∀ {g : G}, g ∈ U → ∀ z : H, g * ((z : G) * a) ∈ U := by
    intro g hg z
    dsimp [U] at hg ⊢
    rcases hg with hA | hBC
    · rcases hA with ⟨x, y, rfl⟩
      let t : H := y * z
      right
      left
      refine ⟨x * t⁻¹, t⁻¹, ?_⟩
      calc
        ((x : G) * a * (y : G)) * ((z : G) * a)
            = (x : G) * (a * (t : G) * a) := by
                simp [t]
                group
        _ = (x : G) * ((t : G)⁻¹ * a^2 * (t : G)⁻¹) := by
                rw [haxa t]
        _ = ((x * t⁻¹ : H) : G) * a^2 * ((t⁻¹ : H) : G) := by
                simp [t]
                group
    · rcases hBC with hB | hC
      · rcases hB with ⟨x, y, rfl⟩
        right
        right
        refine ⟨x, y * z, ?_⟩
        simp
        group
      · rcases hC with ⟨x, y, rfl⟩
        let t : H := y * z⁻¹
        left
        refine ⟨x * t⁻¹, t⁻¹ * z⁻¹, ?_⟩
        calc
          ((x : G) * a^2 * (y : G) * a) * ((z : G) * a)
              = (x : G) * a^2 * (y : G) * (a * (z : G) * a) := by
                  group
          _ = (x : G) * a^2 * (y : G) * ((z : G)⁻¹ * a^2 * (z : G)⁻¹) := by
                  rw [haxa z]
          _ = (x : G) * a^2 * (t : G) * a^2 * ((z⁻¹ : H) : G) := by
                  simp [t]
                  group
          _ = (x : G) * (a^2 * (t : G) * a^2) * ((z⁻¹ : H) : G) := by
                  group
          _ = (x : G) * ((t : G)⁻¹ * a * (t : G)⁻¹) * ((z⁻¹ : H) : G) := by
                  rw [ha2xa2 t]
          _ = ((x * t⁻¹ : H) : G) * a * ((t⁻¹ * z⁻¹ : H) : G) := by
                  simp [t]
                  group
  have hprod_cover : ∀ xs : List H, xs.length ≥ 1 →
      (List.map (fun h : H => (h : G) * a) xs).prod ∈ U := by
    intro xs
    refine List.reverseRecOn xs ?nil ?step
    · intro hlen
      simp at hlen
    · intro ys x ih _hlen
      by_cases hys : ys = []
      · subst ys
        dsimp [U]
        left
        refine ⟨x, 1, ?_⟩
        simp
      · have hyslen : ys.length ≥ 1 := by
          exact Nat.succ_le_iff.mpr (List.length_pos_iff.mpr hys)
        have hq := ih hyslen
        have hprod_append :
            (List.map (fun h : H => (h : G) * a) (ys ++ [x])).prod =
              (List.map (fun h : H => (h : G) * a) ys).prod * ((x : G) * a) := by
          simp [List.map_append, List.prod_append]
        rw [hprod_append]
        exact hU_mul hq x
  have hPsub : P ⊆ U := by
    intro g hg
    rw [hP] at hg
    rcases hg with ⟨xs, hxs, rfl⟩
    exact hprod_cover xs hxs
  have hA_image : A = (fun p : H × H => (p.1 : G) * a * (p.2 : G)) '' Set.univ := by
    ext g
    constructor
    · intro hg
      rcases hg with ⟨x, y, rfl⟩
      exact ⟨(x, y), by simp, rfl⟩
    · intro hg
      rcases hg with ⟨p, _hp, rfl⟩
      exact ⟨p.1, p.2, rfl⟩
  have hB_image : B = (fun p : H × H => (p.1 : G) * a^2 * (p.2 : G)) '' Set.univ := by
    ext g
    constructor
    · intro hg
      rcases hg with ⟨x, y, rfl⟩
      exact ⟨(x, y), by simp, rfl⟩
    · intro hg
      rcases hg with ⟨p, _hp, rfl⟩
      exact ⟨p.1, p.2, rfl⟩
  have hC_image : C = (fun p : H × H => (p.1 : G) * a^2 * (p.2 : G) * a) '' Set.univ := by
    ext g
    constructor
    · intro hg
      rcases hg with ⟨x, y, rfl⟩
      exact ⟨(x, y), by simp, rfl⟩
    · intro hg
      rcases hg with ⟨p, _hp, rfl⟩
      exact ⟨p.1, p.2, rfl⟩
  have himage_bound : ∀ (S : Set G) (f : H × H → G),
      S = f '' Set.univ → S.Finite ∧ S.ncard ≤ (Nat.card H)^2 := by
    intro S f hS
    constructor
    · rw [hS]
      exact Set.finite_univ.image f
    · calc
        S.ncard = (f '' Set.univ).ncard := by rw [hS]
        _ ≤ (Set.univ : Set (H × H)).ncard := by
          exact Set.ncard_image_le (s := (Set.univ : Set (H × H))) (f := f)
        _ = Nat.card (H × H) := Set.ncard_univ (H × H)
        _ = Nat.card H * Nat.card H := Nat.card_prod H H
        _ = (Nat.card H)^2 := by rw [pow_two]
  have hA_bound := himage_bound A (fun p : H × H => (p.1 : G) * a * (p.2 : G)) hA_image
  have hB_bound := himage_bound B (fun p : H × H => (p.1 : G) * a^2 * (p.2 : G)) hB_image
  have hC_bound := himage_bound C (fun p : H × H => (p.1 : G) * a^2 * (p.2 : G) * a) hC_image
  have hUfinite : U.Finite := by
    dsimp [U]
    exact hA_bound.1.union (hB_bound.1.union hC_bound.1)
  have hUcard : U.ncard ≤ 3 * (Nat.card H)^2 := by
    have hUnion : U.ncard ≤ A.ncard + B.ncard + C.ncard := by
      dsimp [U]
      calc
        (A ∪ (B ∪ C)).ncard ≤ A.ncard + (B ∪ C).ncard := Set.ncard_union_le A (B ∪ C)
        _ ≤ A.ncard + (B.ncard + C.ncard) := by
          exact Nat.add_le_add_left (Set.ncard_union_le B C) A.ncard
        _ = A.ncard + B.ncard + C.ncard := by rw [Nat.add_assoc]
    nlinarith [hUnion, hA_bound.2, hB_bound.2, hC_bound.2]
  have hPfinite_set : P.Finite := hUfinite.subset hPsub
  constructor
  · exact hPfinite_set.to_subtype
  · rw [h_def]
    exact (Set.ncard_le_ncard hPsub hUfinite).trans hUcard
