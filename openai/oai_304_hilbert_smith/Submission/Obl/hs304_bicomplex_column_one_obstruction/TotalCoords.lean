import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Submission.Obl.hs304_bicomplex_column_one_obstruction.Cycles

/-!
# Coordinates in the total complex of a first-quadrant bicomplex

For a bicomplex `K` of modules indexed by `ComplexShape.down ℕ` in both directions, the
total complex in degree `m` is the direct sum of the `(K.X s).X t` with `s + t = m`.
We define the projections `proj K m s t h` onto the summands, compute the total
differential on components (`d_proj`: the `(s, t)` component of `D b` is
`d^h b_(s+1,t) + (-1)^s d^v b_(s,t+1)`), and show that the projections are jointly
injective.

The main result, `total_boundary_components`, turns the vanishing of `H_(n+1)` of the total
complex into the existence of a "staircase" of components: for a vertical cycle
`x ∈ K_(1,n)` whose horizontal image is a vertical boundary `d^v y`, the total cycle
`ι(-y) + ι(x)` is a total boundary `D b`, and the components `b_(s,t)` of `b` satisfy
`d^h b_(2,n) - d^v b_(1,n+1) = x` and `d^h b_(s+1,t) + (-1)^s d^v b_(s,t+1) = 0` for
`s ≥ 2`.
-/

namespace Submission.Obl.hs304_bicomplex_column_one_obstruction

open CategoryTheory Limits HomologicalComplex₂

noncomputable section

namespace TotalCoords

variable {R : Type} [Ring R]
variable (K : HomologicalComplex₂ (ModuleCat.{0} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ))

lemma π_eq (i₁ i₂ m : ℕ) (h : i₁ + i₂ = m) :
    ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) (i₁, i₂) =
      m := h

/-- The projection of the total complex in degree `m` onto the summand `(s, t)`. -/
def proj (m s t : ℕ) (h : s + t = m) : (K.total (ComplexShape.down ℕ)).X m ⟶ (K.X s).X t :=
  K.totalDesc (fun i₁ i₂ hi => if h₁ : i₁ = s then
    (K.XXIsoOfEq _ _ _ h₁ (by change i₁ + i₂ = m at hi; omega)).hom else 0)

@[reassoc (attr := simp)]
lemma ι_proj (m s t : ℕ) (h h') :
    K.ιTotal (ComplexShape.down ℕ) s t m h ≫ proj K m s t h' = 𝟙 _ := by
  simp [proj]

@[reassoc]
lemma ι_proj_of_ne (m s t s' t' : ℕ) (h h') (hs : s' ≠ s) :
    K.ιTotal (ComplexShape.down ℕ) s' t' m h ≫ proj K m s t h' = 0 := by
  simp [proj, hs]

@[simp]
lemma proj_ι_apply (m s t : ℕ) (h h') (v : (K.X s).X t) :
    (proj K m s t h').hom ((K.ιTotal (ComplexShape.down ℕ) s t m h).hom v) = v := by
  have := congrArg (fun f => f.hom v) (ι_proj K m s t h h')
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] at this
  exact this

lemma proj_ι_apply_of_ne (m s t s' t' : ℕ) (h h') (hs : s' ≠ s) (v : (K.X s').X t') :
    (proj K m s t h').hom ((K.ιTotal (ComplexShape.down ℕ) s' t' m h).hom v) = 0 := by
  have := congrArg (fun f => f.hom v) (ι_proj_of_ne K m s t s' t' h h' hs)
  simpa using this

lemma d₁_proj_self (m s t : ℕ) (h : s + t = m) :
    K.d₁ (ComplexShape.down ℕ) (s + 1) t m ≫ proj K m s t h = (K.d (s + 1) s).f t := by
  rw [d₁_eq K _ (show (ComplexShape.down ℕ).Rel (s + 1) s from rfl) t m h]
  simp

lemma d₁_proj_of_ne (m s t i₁ i₂ : ℕ) (h : s + t = m) (hi : i₁ ≠ s + 1) :
    K.d₁ (ComplexShape.down ℕ) i₁ i₂ m ≫ proj K m s t h = 0 := by
  rcases i₁ with _ | i
  · rw [d₁_eq_zero K _ 0 i₂ m (by simp), zero_comp]
  · by_cases hm : i + i₂ = m
    · rw [d₁_eq K _ (show (ComplexShape.down ℕ).Rel (i + 1) i from rfl) i₂ m hm]
      simp [ι_proj_of_ne K m s t i i₂ hm h (by omega)]
    · rw [d₁_eq_zero' K _ (show (ComplexShape.down ℕ).Rel (i + 1) i from rfl) i₂ m hm,
        zero_comp]

lemma d₂_proj_self (m s t : ℕ) (h : s + t = m) :
    K.d₂ (ComplexShape.down ℕ) s (t + 1) m ≫ proj K m s t h =
      ((-1 : ℤ) ^ s) • (K.X s).d (t + 1) t := by
  rw [d₂_eq K _ s (show (ComplexShape.down ℕ).Rel (t + 1) t from rfl) m h]
  simp [Units.smul_def]

lemma d₂_proj_of_ne (m s t i₁ i₂ : ℕ) (h : s + t = m) (hi : i₁ ≠ s) :
    K.d₂ (ComplexShape.down ℕ) i₁ i₂ m ≫ proj K m s t h = 0 := by
  rcases i₂ with _ | j
  · rw [d₂_eq_zero K _ i₁ 0 m (by simp), zero_comp]
  · by_cases hm : i₁ + j = m
    · rw [d₂_eq K _ i₁ (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl) m hm]
      simp [ι_proj_of_ne K m s t i₁ j hm h hi]
    · rw [d₂_eq_zero' K _ i₁ (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl) m hm,
        zero_comp]

/-- The `(s, t)` component of the total differential: `d^h` of the `(s + 1, t)` component
plus `(-1)^s` times `d^v` of the `(s, t + 1)` component. -/
lemma d_proj (m s t : ℕ) (h : s + t = m) :
    (K.total (ComplexShape.down ℕ)).d (m + 1) m ≫ proj K m s t h =
      proj K (m + 1) (s + 1) t (by omega) ≫ (K.d (s + 1) s).f t +
        ((-1 : ℤ) ^ s) • (proj K (m + 1) s (t + 1) (by omega) ≫ (K.X s).d (t + 1) t) := by
  apply total.hom_ext
  intro i₁ i₂ hi
  change i₁ + i₂ = m + 1 at hi
  simp only [total_d, Preadditive.comp_add, Preadditive.add_comp, ι_D₁_assoc, ι_D₂_assoc,
    Preadditive.comp_zsmul]
  by_cases h1 : i₁ = s + 1
  · subst h1
    obtain rfl : i₂ = t := by omega
    rw [d₁_proj_self, d₂_proj_of_ne K m s i₂ (s + 1) i₂ h (by omega), ι_proj_assoc,
      ι_proj_of_ne_assoc K (m + 1) s (i₂ + 1) (s + 1) i₂ _ _ (by omega)]
    simp
  · by_cases h2 : i₁ = s
    · subst h2
      obtain rfl : i₂ = t + 1 := by omega
      rw [d₁_proj_of_ne K m i₁ t i₁ (t + 1) h (by omega), d₂_proj_self, ι_proj_assoc,
        ι_proj_of_ne_assoc K (m + 1) (i₁ + 1) t i₁ (t + 1) _ _ (by omega)]
      simp
    · rw [d₁_proj_of_ne K m s t i₁ i₂ h h1, d₂_proj_of_ne K m s t i₁ i₂ h h2,
        ι_proj_of_ne_assoc K (m + 1) (s + 1) t i₁ i₂ _ _ h1,
        ι_proj_of_ne_assoc K (m + 1) s (t + 1) i₁ i₂ _ _ h2]
      simp

/-- `d_proj` on elements. -/
lemma d_proj_apply (m s t : ℕ) (h : s + t = m) (b : (K.total (ComplexShape.down ℕ)).X (m + 1)) :
    (proj K m s t h).hom (((K.total (ComplexShape.down ℕ)).d (m + 1) m).hom b) =
      ((K.d (s + 1) s).f t).hom ((proj K (m + 1) (s + 1) t (by omega)).hom b) +
        ((-1 : ℤ) ^ s) • ((K.X s).d (t + 1) t).hom ((proj K (m + 1) s (t + 1) (by omega)).hom b) := by
  have := congrArg (fun f => f.hom b) (d_proj K m s t h)
  simpa using this

/-- `d_proj_apply` with the neighbouring indices given by equations. -/
lemma d_proj_apply' (m s s' t t' : ℕ) (h : s + t = m) (hs : s' = s + 1) (ht : t' = t + 1)
    (b : (K.total (ComplexShape.down ℕ)).X (m + 1)) :
    (proj K m s t h).hom (((K.total (ComplexShape.down ℕ)).d (m + 1) m).hom b) =
      ((K.d s' s).f t).hom ((proj K (m + 1) s' t (by omega)).hom b) +
        ((-1 : ℤ) ^ s) • ((K.X s).d t' t).hom ((proj K (m + 1) s t' (by omega)).hom b) := by
  subst hs ht
  exact d_proj_apply K m s t h b

/-- The projections onto the summands sum back to the identity. -/
lemma sum_proj_ι (m : ℕ) :
    ∑ s : Fin (m + 1), proj K m s.1 (m - s.1) (by omega) ≫
      K.ιTotal (ComplexShape.down ℕ) s.1 (m - s.1) m (π_eq _ _ _ (by omega)) = 𝟙 _ := by
  apply total.hom_ext
  intro i₁ i₂ hi
  change i₁ + i₂ = m at hi
  rw [Preadditive.comp_sum, Category.comp_id,
    Finset.sum_eq_single ⟨i₁, by omega⟩]
  · obtain rfl : i₂ = m - i₁ := by omega
    simp
  · intro s _ hs
    rw [ι_proj_of_ne_assoc K m s.1 (m - s.1) i₁ i₂ _ _
      (fun h => hs (Fin.ext h.symm)), zero_comp]
  · simp

/-- The projections onto the summands are jointly injective. -/
lemma eq_zero_of_proj (m : ℕ) (z : (K.total (ComplexShape.down ℕ)).X m)
    (hz : ∀ s t (h : s + t = m), (proj K m s t h).hom z = 0) : z = 0 := by
  have := congrArg (fun f => f.hom z) (sum_proj_ι K m)
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    hz, map_zero, Finset.sum_const_zero, ModuleCat.hom_id, LinearMap.id_apply] at this
  exact this.symm

end TotalCoords

open TotalCoords

/-- From `H_(n+1)(Tot K) = 0`: a vertical cycle `x ∈ K_(1,n)` whose horizontal image is a
vertical boundary `d^v y` yields a family `b_(s,t)`, `s + t = n + 2` (the components of a
total preimage of `ι(-y) + ι(x)`), with `d^h b_(2,n) - d^v b_(1,n+1) = x` and
`d^h b_(s+1,t) + (-1)^s d^v b_(s,t+1) = 0` whenever `s + t = n + 1` and `2 ≤ s`. -/
theorem total_boundary_components {R : Type} [Ring R]
    (K : HomologicalComplex₂ (ModuleCat.{0} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ))
    (n : ℕ)
    (hTot : Subsingleton ((K.total (ComplexShape.down ℕ)).homology (n + 1)))
    (x : (K.X 1).X n) (y : (K.X 0).X (n + 1))
    (hx : ∀ m, ((K.X 1).d n m).hom x = 0)
    (hxy : ((K.d 1 0).f n).hom x = ((K.X 0).d (n + 1) n).hom y) :
    ∃ b : ∀ s t : ℕ, s + t = n + 2 → (K.X s).X t,
      ((K.d 2 1).f n).hom (b 2 n (by omega)) -
          ((K.X 1).d (n + 1) n).hom (b 1 (n + 1) (by omega)) = x ∧
      ∀ s t (h : s + t = n + 1), 2 ≤ s →
        ((K.d (s + 1) s).f t).hom (b (s + 1) t (by omega)) +
          ((-1 : ℤ) ^ s) • ((K.X s).d (t + 1) t).hom (b s (t + 1) (by omega)) = 0 := by
  set T := K.total (ComplexShape.down ℕ)
  let c : T.X (n + 1) :=
    (K.ιTotal (ComplexShape.down ℕ) 0 (n + 1) (n + 1) (π_eq _ _ _ (by omega))).hom (-y) +
      (K.ιTotal (ComplexShape.down ℕ) 1 n (n + 1) (π_eq _ _ _ (by omega))).hom x
  -- the components of `c`
  have hc0 : ∀ h, (proj K (n + 1) 0 (n + 1) h).hom c = -y := by
    intro h
    simp [c, proj_ι_apply_of_ne K (n + 1) 0 (n + 1) 1 n _ _ (by omega)]
  have hc1 : ∀ h, (proj K (n + 1) 1 n h).hom c = x := by
    intro h
    simp [c, proj_ι_apply_of_ne K (n + 1) 1 n 0 (n + 1) _ _ (by omega)]
  have hc2 : ∀ s t (h : s + t = n + 1), 2 ≤ s → (proj K (n + 1) s t h).hom c = 0 := by
    intro s t h hs
    simp [c, proj_ι_apply_of_ne K (n + 1) s t 0 (n + 1) _ _ (by omega),
      proj_ι_apply_of_ne K (n + 1) s t 1 n _ _ (by omega)]
  -- `c` is a total cycle
  have hcycle : (T.d (n + 1) n).hom c = 0 := by
    apply eq_zero_of_proj K n
    intro s t h
    by_cases hs0 : s = 0
    · subst hs0
      obtain rfl : t = n := by omega
      rw [d_proj_apply' K t 0 1 t (t + 1) h rfl rfl, hc1, hc0, hxy]
      simp
    by_cases hs1 : s = 1
    · subst hs1
      obtain rfl : n = t + 1 := by omega
      rw [d_proj_apply' K (t + 1) 1 2 t (t + 1) h rfl rfl, hc1, hc2 _ _ _ (by omega), hx]
      simp
    · rw [d_proj_apply, hc2 _ _ _ (by omega), hc2 _ _ _ (by omega)]
      simp
  obtain ⟨b, hb⟩ := Cycles.boundary_of_subsingleton T (n + 1) hTot
    (Cycles.mk T (n + 1) c hcycle)
  change (T.d (n + 1 + 1) (n + 1)).hom b = c at hb
  refine ⟨fun s t h => (proj K (n + 1 + 1) s t h).hom b, ?_, ?_⟩
  · have := d_proj_apply' K (n + 1) 1 2 n (n + 1) (by omega) rfl rfl b
    rw [hb, hc1] at this
    simp only [pow_one, neg_smul, one_smul] at this
    rw [this, ← sub_eq_add_neg]
  · intro s t h hs
    have := d_proj_apply K (n + 1) s t h b
    rw [hb, hc2 s t h hs] at this
    exact this.symm

end

end Submission.Obl.hs304_bicomplex_column_one_obstruction
