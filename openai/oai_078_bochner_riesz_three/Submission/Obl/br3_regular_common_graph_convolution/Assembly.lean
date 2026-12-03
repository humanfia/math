import Submission.Obl.br3_regular_common_graph_convolution.GraphConvolution
import Submission.Obl.br3_regular_common_graph_convolution.GraphDRC
import Submission.Obl.br3_regular_common_graph_convolution.Parameters
import Submission.Lib.BR3Transport

namespace Submission.Obl.br3_regular_common_graph_convolution

open Finset

/-- The only regular-extraction input needed by the convolution assembly. -/
def RegularPreparation (Reg : ℕ → Finset ℝ → Prop) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ R : ℕ, ∀ r : ℕ, 0 < r → R ≤ r →
    ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D →
    ∀ θ : ℝ, δ^(η/4) ≤ θ → θ ≤ 1 →
    ∀ (A B C : Finset ℝ) (H : ℝ → Finset (ℝ × ℝ)),
    B.Nonempty → (∀ x ∈ B, x ∈ Set.Icc (0 : ℝ) 1) →
    (∀ x ∈ B, ∀ y ∈ B, x ≠ y → δ ≤ |x-y|) →
    (∀ c ∈ C, H c ⊆ A.product B ∧ θ*A.card*B.card ≤ ((H c).card : ℝ)) →
    ∃ B' C₁ : Finset ℝ, B' ⊆ B ∧ B'.Nonempty ∧ Reg r B' ∧
      δ^η*B.card ≤ (B'.card : ℝ) ∧ C₁ ⊆ C ∧
      θ*δ^(η/2)*C.card ≤ 4*(C₁.card : ℝ) ∧
      ∀ c ∈ C₁, θ*A.card*B'.card ≤
        2*(((H c).filter (fun p => p.2 ∈ B')).card : ℝ)

/-- Assembly of regular preparation, tuple choice, and exact weighted convolution. -/
theorem assemble (Reg : ℕ → Finset ℝ → Prop) (prepare : RegularPreparation Reg) : ∀ η : ℝ, 0 < η → ∃ R : ℕ, ∀ r : ℕ, 0 < r → R ≤ r → ∀ K : ℕ, 0 < K → ∀ τ : ℝ, 0 < τ → ∃ e D : ℝ, 0 < e ∧ e ≤ τ ∧ 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < min D 1 → ∀ A B C : Finset ℝ, A.Nonempty → B.Nonempty → C.Nonempty → (∀ U ∈ ({A, B, C} : Finset (Finset ℝ)), (∀ x ∈ U, x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x-y|)) → (∀ c ∈ C, ∃ H : Finset (ℝ × ℝ), H ⊆ A.product B ∧ δ^e*A.card*B.card ≤ (H.card : ℝ) ∧ ((H.image (fun p => ⌊(p.1+c*p.2)/δ⌋)).card : ℝ) < δ^(-e)*A.card) → ∃ B' C' : Finset ℝ, B' ⊆ B ∧ C' ⊆ C ∧ B'.Nonempty ∧ C'.Nonempty ∧ δ^η*B.card ≤ (B'.card : ℝ) ∧ δ^(η+τ)*C.card ≤ (C'.card : ℝ) ∧ Reg r B' ∧ ∀ c₀ ∈ C', ∀ c : Fin K → ℝ, (∀ i, c i ∈ C') → ∃ X S : Finset ℤ, ∃ ν : ℤ → ℝ, X.Nonempty ∧ (X.card : ℝ) ≤ δ^(-τ)*A.card ∧ (∀ x ∈ X, |(x : ℝ)| ≤ 2/δ) ∧ (∀ z ∈ S, |(z : ℝ)| ≤ 2*(K : ℝ)/δ) ∧ (∀ z : ℤ, 0 ≤ ν z) ∧ (∑ z ∈ S, ν z) = 1 ∧ (∀ z : ℤ, ν z = ((Finset.univ.filter (fun y : Fin K → ↥B' => (∑ i : Fin K, ⌊(c i-c₀)*(y i : ℝ)/δ⌋) = z)).card : ℝ) / (B'.card : ℝ)^K) ∧ δ^τ*X.card ≤ (∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ S, ∑ w ∈ S, if x+z=y+w then ν z*ν w else 0) := by
  classical
  intro η hη
  obtain ⟨R,hR⟩ := prepare η hη
  refine ⟨R,?_⟩
  intro r hr hRr K hK τ hτ
  obtain ⟨D₀,hD₀,hprepare⟩ := hR r hr hRr
  obtain ⟨t,e,s,D₁,he,heτ,heη,hs,hD₁,hparameters⟩ := convolution_parameters η τ hη hτ K hK
  refine ⟨e,min D₀ D₁,he,heτ,lt_min hD₀ hD₁,?_⟩
  intro δ hδ hδsmall A B C hA hB hC hgeom hbad
  have hδD : δ < min D₀ D₁ := (lt_min_iff.mp hδsmall).1
  have hδ1 : δ ≤ 1 := ((lt_min_iff.mp hδsmall).2).le
  have hδD₀ : δ < D₀ := lt_of_lt_of_le hδD (min_le_left _ _)
  have hδD₁ : δ < D₁ := lt_of_lt_of_le hδD (min_le_right _ _)
  have hboxA := (hgeom A (by simp)).1
  have hboxB := (hgeom B (by simp)).1
  have hboxC := (hgeom C (by simp)).1
  have hsepA := (hgeom A (by simp)).2
  have hsepB := (hgeom B (by simp)).2
  have hsepC := (hgeom C (by simp)).2
  have hchoose : ∀ c : ℝ, ∃ H : Finset (ℝ × ℝ), H ⊆ A.product B ∧
      (c ∈ C → δ^e*A.card*B.card ≤ (H.card : ℝ) ∧
        ((H.image (slopeBin δ c)).card : ℝ) < δ^(-e)*A.card) := by
    intro c
    by_cases hc : c ∈ C
    · obtain ⟨H,hH,hcard,hbins⟩ := hbad c hc
      exact ⟨H,hH,fun _ => ⟨hcard,hbins⟩⟩
    · exact ⟨∅,empty_subset _,fun h => False.elim (hc h)⟩
  choose H hH using hchoose
  have hθ : 0 < δ^e := Real.rpow_pos_of_pos hδ e
  have hρ : 0 < δ^s := Real.rpow_pos_of_pos hδ s
  have hL : 0 < δ^(-e) := Real.rpow_pos_of_pos hδ (-e)
  obtain ⟨B',C₁,hB'B,hB'ne,hReg,hB'pop,hC₁C,hC₁pop,hC₁dense⟩ :=
    hprepare δ hδ hδD₀ (δ^e)
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 heη)
      (Real.rpow_le_one hδ.le hδ1 he.le) A B C H hB hboxB hsepB
      (fun c hc => ⟨(hH c).1,((hH c).2 hc).1⟩)
  let J (c : ℝ) := (H c).filter (fun p => p.2 ∈ B')
  have hJAB (c : ℝ) : J c ⊆ A.product B' := by
    intro p hp
    exact mem_product.mpr ⟨(mem_product.mp ((hH c).1 (mem_filter.mp hp).1)).1,
      (mem_filter.mp hp).2⟩
  have hJdense (c : ℝ) (hc : c ∈ C₁) :
      (δ^e/2)*A.card*B'.card ≤ ((J c).card : ℝ) := by
    have h := hC₁dense c hc
    dsimp [J]
    linarith
  have hJbins (c : ℝ) (hc : c ∈ C₁) :
      (((J c).image (slopeBin δ c)).card : ℝ) ≤ δ^(-e)*A.card :=
    (Nat.cast_le.mpr (card_le_card (image_subset_image (filter_subset _ _)))).trans
      (((hH c).2 (hC₁C hc)).2.le)
  have hCpos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC.card_pos
  have hC₁pos : (0 : ℝ) < C₁.card := by
    have hp : 0 < δ^e*δ^(η/2)*C.card := by positivity
    nlinarith [hC₁pop]
  have hC₁one : (1 : ℝ) ≤ C₁.card := by exact_mod_cast Nat.cast_pos.mp hC₁pos
  have hCcard : (C.card : ℝ) ≤ 3/δ := by
    have hbound := Submission.Lib.BR3Transport.separated_interval_card_le C hδ
      (show (0 : ℝ) ≤ 1 by norm_num) hboxC hsepC
    have hinv : 1 ≤ 1/δ := (le_div_iff₀ hδ).mpr (by simpa using hδ1)
    simp only [div_eq_mul_inv, one_mul] at hbound hinv ⊢
    linarith
  have hC₁card : (C₁.card : ℝ) ≤ 3/δ :=
    (Nat.cast_le.mpr (card_le_card hC₁C)).trans hCcard
  obtain ⟨hdelete,hpopulation,henergy⟩ := hparameters δ hδ hδD₁
  have herr : (C₁.card : ℝ)^(K+1)*(δ^s)^t ≤ (δ^e/2)^t/2*C₁.card := by
    calc
      _ ≤ (3/δ)^(K+1)*(δ^s)^t := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hC₁card _) (by positivity)
      _ ≤ (δ^e/2)^t/2 := hdelete
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hC₁one
  obtain ⟨C',hC'C₁,hC'size,hcommon⟩ := graph_tuple_drc A B' C₁ hA hB'ne J
    (δ^e/2) (δ^s) (by positivity) hρ.le K t
    (fun c _ => hJAB c) hJdense
  have hC'lower : (δ^e/2)^t/2*C₁.card ≤ (C'.card : ℝ) := by linarith
  have hC'pop : δ^(η+τ)*C.card ≤ (C'.card : ℝ) := by
    calc
      _ ≤ ((δ^e/2)^t*δ^e*δ^(η/2)/8)*C.card :=
        mul_le_mul_of_nonneg_right hpopulation (Nat.cast_nonneg _)
      _ ≤ (δ^e/2)^t/2*C₁.card := by
        have h := mul_le_mul_of_nonneg_left hC₁pop
          (show (0 : ℝ) ≤ (δ^e/2)^t/8 by positivity)
        nlinarith [h]
      _ ≤ _ := hC'lower
  have hC'ne : C'.Nonempty := card_pos.mp (Nat.cast_pos.mp
    (lt_of_lt_of_le (by positivity : 0 < δ^(η+τ)*C.card) hC'pop))
  refine ⟨B',C',hB'B,fun x hx => hC₁C (hC'C₁ hx),hB'ne,hC'ne,hB'pop,hC'pop,hReg,?_⟩
  intro c₀ hc₀ c hc
  obtain ⟨G,hGAB,hGdense,hGc₀,hGc⟩ := hcommon c₀ hc₀ c hc
  have hGbins₀ : ((G.image (slopeBin δ c₀)).card : ℝ) ≤ δ^(-e)*A.card :=
    (Nat.cast_le.mpr (card_le_card (image_subset_image hGc₀))).trans
      (hJbins c₀ (hC'C₁ hc₀))
  have hGbins (i : Fin K) : ((G.image (slopeBin δ (c i))).card : ℝ) ≤ δ^(-e)*A.card :=
    (Nat.cast_le.mpr (card_le_card (image_subset_image (hGc i)))).trans
      (hJbins (c i) (hC'C₁ (hc i)))
  obtain ⟨X,S,ν,hX,hXcard,hXbound,hSbound,hν,hνmass,hνlaw,hconv⟩ :=
    common_graph_convolution K hK δ (δ^s) (δ^(-e)) hδ hδ1 hρ hL A B' hA hB'ne
      hboxA (fun y hy => hboxB y (hB'B hy)) hsepA
      c₀ (hboxC c₀ (hC₁C (hC'C₁ hc₀))) c
      (fun i => hboxC (c i) (hC₁C (hC'C₁ (hc i))))
      G hGAB hGdense hGbins₀ hGbins
  refine ⟨X,S,ν,hX,?_,hXbound,hSbound,hν,hνmass,hνlaw,?_⟩
  · exact hXcard.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : -τ ≤ -e)) (Nat.cast_nonneg _))
  · calc
      _ ≤ (((δ^s)^3/(32*(K : ℝ)*(δ^(-e))^3))^K/2)*X.card :=
        mul_le_mul_of_nonneg_right henergy (Nat.cast_nonneg _)
      _ = (X.card : ℝ)/2 * ((δ^s)^3/(32*(K : ℝ)*(δ^(-e))^3))^K := by ring
      _ ≤ _ := hconv

end Submission.Obl.br3_regular_common_graph_convolution
