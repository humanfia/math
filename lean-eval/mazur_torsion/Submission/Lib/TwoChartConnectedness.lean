-- Adapted from: here:o047
import Mathlib
import Submission.Lib.TwoChartSections
namespace Submission.Lib.TwoChartConnectedness
noncomputable section
variable {S D R : Type*} [CommRing S] [CommRing D] [CommRing R]
/-- Reduction modulo a single element. -/
abbrev reduceBy (d : S) := Ideal.Quotient.mk (Ideal.span {d})
private theorem reduceBy_eq_iff (d x y : S) :
    reduceBy d x = reduceBy d y ↔ d ∣ x - y :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton
private theorem map_reduceBy_eq [Algebra R S] [Algebra R D] (f : S →ₐ[R] D)
    (π : R) {x y : S} (h : reduceBy (algebraMap R S π) x = reduceBy (algebraMap R S π) y) :
    reduceBy (algebraMap R D π) (f x) = reduceBy (algebraMap R D π) (f y) := by
  obtain ⟨t, ht⟩ := (reduceBy_eq_iff ..).mp h
  exact (reduceBy_eq_iff ..).mpr ⟨f t, by rw [← map_sub, ht, map_mul, f.commutes]⟩
private def improve (x : S) : S := x * x * (3 - 2 * x)
private theorem map_improve {F : Type*} [FunLike F S D] [RingHomClass F S D]
    (f : F) (x : S) : f (improve x) = improve (f x) := by
  simp only [improve, map_mul, map_sub, map_ofNat]
private theorem improve_of_idempotent {x : S} (h : IsIdempotentElem x) : improve x = x := by
  change x * x = x at h
  unfold improve
  rw [h]
  linear_combination -2 * h
private theorem improve_difference {d x y : S} {n : ℕ}
    (h : IsIdempotentElem (reduceBy d x)) (hxy : reduceBy d x = reduceBy d y)
    (hn : d ^ n ∣ x - y) : d ^ (n+1) ∣ improve x - improve y := by
  let q := 3 * (x+y) - 2 * (x*x + x*y + y*y)
  have hq : d ∣ q := by
    rw [← sub_zero q]
    apply (reduceBy_eq_iff ..).mp
    change (reduceBy d) (3 * (x+y) - 2 * (x*x + x*y + y*y)) = (reduceBy d) 0
    simp only [map_sub, map_add, map_mul, map_ofNat, map_zero, ← hxy]
    change reduceBy d x * reduceBy d x = reduceBy d x at h
    linear_combination -6 * h
  convert mul_dvd_mul hn hq using 1
  · exact pow_succ d n
  · dsimp [improve, q]
    ring
/-- When the difference map has Noetherian cokernel, any compatible
idempotent modulo π is the reduction of an element in the exact equalizer.
Apply this to the product of the two chart rings and the two restrictions
from that product to the common overlap. -/
theorem lift_equalizer_idempotent [Algebra R S] [Algebra R D] (f g : S →ₐ[R] D)
    [IsNoetherian R (D ⧸ LinearMap.range (f.toLinearMap - g.toLinearMap))]
    (π : R) (x : S) (hx : IsIdempotentElem (reduceBy (algebraMap R S π) x))
    (hfg : reduceBy (algebraMap R D π) (f x) = reduceBy (algebraMap R D π) (g x)) :
    ∃ z : S, f z = g z ∧ reduceBy (algebraMap R S π) z = reduceBy (algebraMap R S π) x := by
  let s := algebraMap R S π
  let d := algebraMap R D π
  have lifts (n : ℕ) : ∃ y : S, reduceBy s y = reduceBy s x ∧ d ^ (n+1) ∣ f y - g y := by
    induction n with
    | zero => exact ⟨x, rfl, by simpa using (reduceBy_eq_iff ..).mp hfg⟩
    | succ n ih =>
      obtain ⟨y, hy, hn⟩ := ih
      have he : IsIdempotentElem (reduceBy s y) := hy.symm ▸ hx
      have hf : reduceBy d (f (y*y)) = reduceBy d (f y) :=
        map_reduceBy_eq f π (by simpa only [map_mul] using he.eq)
      refine ⟨improve y, ?_, ?_⟩
      · rw [map_improve, improve_of_idempotent he, hy]
      · rw [map_improve, map_improve]
        exact improve_difference (by simpa only [IsIdempotentElem, map_mul] using hf)
          ((map_reduceBy_eq f π hy).trans (hfg.trans (map_reduceBy_eq g π hy).symm)) hn
  obtain ⟨k, hk⟩ := Submission.Lib.TwoChartSections.lift_kernel
    (f.toLinearMap - g.toLinearMap) π
  obtain ⟨y, hy, t, ht⟩ := lifts k
  obtain ⟨z, w, hz, hw⟩ := hk 1 y t (by
    change f y - g y = π ^ (1+k) • t
    simpa only [Algebra.smul_def, map_pow, Nat.add_comm 1 k, d] using ht)
  refine ⟨z, sub_eq_zero.mp hz, ?_⟩
  apply Eq.trans _ hy
  symm
  apply (reduceBy_eq_iff ..).mpr
  exact ⟨w, by rw [hw, pow_one, Algebra.smul_def]; abel⟩
/-- If the exact equalizer consists of constants, its reduction at a maximal
principal ideal has only trivial compatible idempotents. -/
theorem equalizer_idempotent_eq_zero_or_one [Algebra R S] [Algebra R D]
    (f g : S →ₐ[R] D) [IsNoetherian R (D ⧸ LinearMap.range (f.toLinearMap - g.toLinearMap))]
    (hconst : ∀ z : S, f z = g z → z ∈ Set.range (algebraMap R S))
    (π : R) [hπ : (Ideal.span {π}).IsMaximal] (x : S)
    (hx : IsIdempotentElem (reduceBy (algebraMap R S π) x))
    (hfg : reduceBy (algebraMap R D π) (f x) = reduceBy (algebraMap R D π) (g x)) :
    reduceBy (algebraMap R S π) x = 0 ∨ reduceBy (algebraMap R S π) x = 1 := by
  let J := Ideal.span {algebraMap R S π}
  rcases subsingleton_or_nontrivial (S ⧸ J) with h | h
  · exact Or.inl (Subsingleton.elim _ _)
  let c : (R ⧸ Ideal.span {π}) →+* (S ⧸ J) := Ideal.quotientMap J
    (algebraMap R S) ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton_self _))
  let := Ideal.Quotient.field (Ideal.span {π})
  obtain ⟨z, hz, hzx⟩ := lift_equalizer_idempotent f g π x hx hfg
  obtain ⟨r, rfl⟩ := hconst z hz
  have hc : c (reduceBy π r) = reduceBy (algebraMap R S π) x := hzx
  have he : IsIdempotentElem (reduceBy π r) := by
    apply c.injective
    simpa only [map_mul, hc] using hx.eq
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp he with h | h
  · exact Or.inl (hc.symm.trans (by rw [h, map_zero]))
  · exact Or.inr (hc.symm.trans (by rw [h, map_one]))
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] [Algebra R D]
/-- The map of reductions induced by a morphism of algebras. -/
def mapReduction (π : R) (f : A →ₐ[R] B) :
    (A ⧸ Ideal.span {algebraMap R A π}) →+* (B ⧸ Ideal.span {algebraMap R B π}) :=
  Ideal.quotientMap _ f.toRingHom ((Ideal.span_singleton_le_iff_mem _).mpr (by
    change f (algebraMap R A π) ∈ Ideal.span {algebraMap R B π}
    rw [f.commutes]
    exact Ideal.mem_span_singleton_self _))
/-- Any compatible pair of residual idempotents on two charts is trivial
when all sections on both charts that agree on the overlap are constant. -/
theorem chart_idempotents_eq_zero_or_one (f : A →ₐ[R] D) (g : B →ₐ[R] D)
    [IsNoetherian R (D ⧸ (f.toLinearMap.range ⊔ g.toLinearMap.range))]
    (hconst : ∀ a b, f a = g b → ∃ r : R, algebraMap R A r = a ∧ algebraMap R B r = b)
    (π : R) [(Ideal.span {π}).IsMaximal]
    (a : A ⧸ Ideal.span {algebraMap R A π}) (b : B ⧸ Ideal.span {algebraMap R B π})
    (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (hab : mapReduction π f a = mapReduction π g b) :
    (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) := by
  let F := f.comp (AlgHom.fst R A B)
  let G := g.comp (AlgHom.snd R A B)
  have hr : (F.toLinearMap - G.toLinearMap).range = f.toLinearMap.range ⊔ g.toLinearMap.range := by
    rw [show F.toLinearMap - G.toLinearMap = f.toLinearMap.coprod (-g.toLinearMap) by
      ext x <;> simp [F, G, sub_eq_add_neg], LinearMap.range_coprod, LinearMap.range_neg]
  have : IsNoetherian R (D ⧸ (F.toLinearMap - G.toLinearMap).range) :=
    hr ▸ inferInstanceAs (IsNoetherian R (D ⧸ (f.toLinearMap.range ⊔ g.toLinearMap.range)))
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective b
  let x : A × B := (u,v)
  let s := algebraMap R (A × B) π
  have he : IsIdempotentElem (reduceBy s x) := by
    change reduceBy s x * reduceBy s x = reduceBy s x
    rw [← map_mul, reduceBy_eq_iff]
    obtain ⟨t, ht⟩ := (reduceBy_eq_iff (algebraMap R A π) (u*u) u).mp (by
      rw [map_mul]; exact ha.eq)
    obtain ⟨w, hw⟩ := (reduceBy_eq_iff (algebraMap R B π) (v*v) v).mp (by
      rw [map_mul]; exact hb.eq)
    exact ⟨(t,w), Prod.ext ht hw⟩
  have hc (z : A × B) (h : F z = G z) : z ∈ Set.range (algebraMap R (A × B)) := by
    obtain ⟨r, hr, hr'⟩ := hconst _ _ h
    exact ⟨r, Prod.ext hr hr'⟩
  rcases equalizer_idempotent_eq_zero_or_one F G hc π x he hab with h | h
  · left
    exact ⟨(congrArg (mapReduction π (AlgHom.fst R A B)) h).trans (map_zero _),
      (congrArg (mapReduction π (AlgHom.snd R A B)) h).trans (map_zero _)⟩
  · right
    exact ⟨(congrArg (mapReduction π (AlgHom.fst R A B)) h).trans (map_one _),
      (congrArg (mapReduction π (AlgHom.snd R A B)) h).trans (map_one _)⟩
/-- A topological fiber covered by the spectra of the two reduced chart
rings is preconnected if the exact common sections are constant and the
cokernel of the overlap map is Noetherian. -/
theorem preconnected_of_two_charts (f : A →ₐ[R] D) (g : B →ₐ[R] D)
    [IsNoetherian R (D ⧸ (f.toLinearMap.range ⊔ g.toLinearMap.range))]
    (hconst : ∀ a b, f a = g b → ∃ r : R, algebraMap R A r = a ∧ algebraMap R B r = b)
    (π : R) [(Ideal.span {π}).IsMaximal] {T : Type*} [TopologicalSpace T]
    (u : PrimeSpectrum (A ⧸ Ideal.span {algebraMap R A π}) → T)
    (v : PrimeSpectrum (B ⧸ Ideal.span {algebraMap R B π}) → T)
    (hu : Continuous u) (hv : Continuous v) (hcover : ∀ t, t ∈ Set.range u ∨ t ∈ Set.range v)
    (hfg : u ∘ PrimeSpectrum.comap (mapReduction π f) =
      v ∘ PrimeSpectrum.comap (mapReduction π g)) : PreconnectedSpace T := by
  apply preconnectedSpace_iff_clopen.mpr
  intro s hs
  obtain ⟨a, ha, hU⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen (hs.preimage hu)
  obtain ⟨b, hb, hV⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen (hs.preimage hv)
  have hab : mapReduction π f a = mapReduction π g b := by
    apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem (ha.map _) (hb.map _)
    apply SetLike.ext'
    change PrimeSpectrum.comap (mapReduction π f) ⁻¹' (PrimeSpectrum.basicOpen a : Set _) =
      PrimeSpectrum.comap (mapReduction π g) ⁻¹' (PrimeSpectrum.basicOpen b : Set _)
    rw [← hU, ← hV, ← Set.preimage_comp, ← Set.preimage_comp, hfg]
  rcases chart_idempotents_eq_zero_or_one f g hconst π a b ha hb hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · left
    rw [Set.eq_empty_iff_forall_notMem]
    intro t ht
    rcases hcover t with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact (show x ∉ u ⁻¹' s by rw [hU, PrimeSpectrum.basicOpen_zero]; exact id) ht
    · exact (show x ∉ v ⁻¹' s by rw [hV, PrimeSpectrum.basicOpen_zero]; exact id) ht
  · right
    apply Set.eq_univ_of_forall
    intro t
    rcases hcover t with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact (show x ∈ u ⁻¹' s by rw [hU, PrimeSpectrum.basicOpen_one]; trivial)
    · exact (show x ∈ v ⁻¹' s by rw [hV, PrimeSpectrum.basicOpen_one]; trivial)
end
end Submission.Lib.TwoChartConnectedness
