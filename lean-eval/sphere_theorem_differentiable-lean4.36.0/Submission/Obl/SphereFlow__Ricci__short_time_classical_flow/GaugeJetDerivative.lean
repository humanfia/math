import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.InverseJets

/-! Identification of the spatial derivatives used in the DeTurck jet formula. -/

open Set
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDFRegularity

open ScalarJet

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X} {d : ℕ}
  (hU : IsOpen U) (dir : Fin d → X)
  (H0 : X → Fin d → Fin d → ℝ) (H1 : X → Fin d → Fin d → Fin d → ℝ)
  (H2 : X → Fin d → Fin d → Fin d → Fin d → ℝ)
  (hH0 : ∀ i j, ContDiffOn ℝ ∞ (fun x => H0 x i j) U)
  (hH1 : ∀ a i j, ContDiffOn ℝ ∞ (fun x => H1 x a i j) U)
  (hD0 : ∀ a i j, EqOn (D (dir a) (fun x => H0 x i j)) (fun x => H1 x a i j) U)
  (hD1 : ∀ a b i j, EqOn (D (dir a) (fun x => H1 x b i j)) (fun x => H2 x a b i j) U)
  (hdet : ∀ x ∈ U, (Matrix.of (H0 x)).det ≠ 0)

include hU hH0 hD0 hdet in
lemma inv_D_jet (r : Fin d) {x : X} (hx : x ∈ U) (i j : Fin d) :
    D (dir r) (fun y => RDF.inv (H0 y) i j) x = RDF.dinv (RDF.inv (H0 x)) (H1 x) r i j := by
  rw [inv_D hU H0 hH0 hdet (dir r) hx i j]
  unfold RDF.dinv
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [hD0 r a b hx]

include hU hH1 hD1 in
lemma chrK_D (r : Fin d) {x : X} (hx : x ∈ U) (i j l : Fin d) :
    D (dir r) (fun y => RDF.chrK (H1 y) i j l) x = RDF.dchrK (H2 x) r i j l := by
  unfold RDF.chrK RDF.dchrK
  rw [D_const_mul hU (((hH1 i j l).add (hH1 j i l)).sub (hH1 l i j)) (1 / 2) (dir r) hx]
  dsimp only
  rw [D_sub hU ((hH1 i j l).add (hH1 j i l)) (hH1 l i j) (dir r) hx]
  dsimp only
  rw [D_add hU (hH1 i j l) (hH1 j i l) (dir r) hx]
  dsimp only
  rw [hD1 r i j l hx, hD1 r j i l hx, hD1 r l i j hx]

include hU hH0 hH1 hD0 hD1 hdet in
lemma chr2_D (r : Fin d) {x : X} (hx : x ∈ U) (k i j : Fin d) :
    D (dir r) (fun y => RDF.chr2 (RDF.inv (H0 y)) (H1 y) k i j) x =
      RDF.dchr2 (RDF.inv (H0 x)) (H1 x) (H2 x) r k i j := by
  unfold RDF.chr2 RDF.dchr2
  rw [D_sum hU _ (fun l => (inv_contDiffOn H0 hH0 hdet k l).mul
    (chrK_contDiffOn H1 hH1 i j l)) (dir r) hx]
  dsimp only
  apply Finset.sum_congr rfl
  intro l _
  rw [D_mul hU (inv_contDiffOn H0 hH0 hdet k l) (chrK_contDiffOn H1 hH1 i j l) (dir r) hx]
  dsimp only
  rw [inv_D_jet hU dir H0 H1 hH0 hD0 hdet r hx k l,
    chrK_D hU dir H1 H2 hH1 hD1 r hx i j l]

include hU hH0 hH1 hD0 hD1 hdet in
/-- The array `ddeT` is the actual spatial derivative of the coordinate
DeTurck velocity, for arbitrary smooth metric and background jets. -/
lemma deT_D (B0 : X → Fin d → Fin d → ℝ)
    (B1 : X → Fin d → Fin d → Fin d → ℝ)
    (B2 : X → Fin d → Fin d → Fin d → Fin d → ℝ)
    (hB0 : ∀ i j, ContDiffOn ℝ ∞ (fun x => B0 x i j) U)
    (hB1 : ∀ a i j, ContDiffOn ℝ ∞ (fun x => B1 x a i j) U)
    (hDB0 : ∀ a i j, EqOn (D (dir a) (fun x => B0 x i j)) (fun x => B1 x a i j) U)
    (hDB1 : ∀ a b i j, EqOn (D (dir a) (fun x => B1 x b i j)) (fun x => B2 x a b i j) U)
    (hdetB : ∀ x ∈ U, (Matrix.of (B0 x)).det ≠ 0)
    (r : Fin d) {x : X} (hx : x ∈ U) (k : Fin d) :
    D (dir r) (fun y => RDF.deT (RDF.inv (H0 y)) (H1 y) (RDF.inv (B0 y)) (B1 y) k) x =
      RDF.ddeT (RDF.inv (H0 x)) (H1 x) (H2 x) (RDF.inv (B0 x)) (B1 x) (B2 x) r k := by
  have hΔ (i j : Fin d) : ContDiffOn ℝ ∞
      (fun y => RDF.chr2 (RDF.inv (H0 y)) (H1 y) k i j -
        RDF.chr2 (RDF.inv (B0 y)) (B1 y) k i j) U :=
    (chr2_contDiffOn H0 H1 hH0 hH1 hdet k i j).sub
      (chr2_contDiffOn B0 B1 hB0 hB1 hdetB k i j)
  unfold RDF.deT RDF.ddeT
  rw [D_sum hU _ (fun i => smooth_sum _
    (fun j => (inv_contDiffOn H0 hH0 hdet i j).mul (hΔ i j))) (dir r) hx]
  dsimp only
  apply Finset.sum_congr rfl
  intro i _
  rw [D_sum hU _ (fun j => (inv_contDiffOn H0 hH0 hdet i j).mul (hΔ i j)) (dir r) hx]
  dsimp only
  apply Finset.sum_congr rfl
  intro j _
  rw [D_mul hU (inv_contDiffOn H0 hH0 hdet i j) (hΔ i j) (dir r) hx]
  dsimp only
  rw [D_sub hU (chr2_contDiffOn H0 H1 hH0 hH1 hdet k i j)
    (chr2_contDiffOn B0 B1 hB0 hB1 hdetB k i j) (dir r) hx]
  dsimp only
  rw [inv_D_jet hU dir H0 H1 hH0 hD0 hdet r hx i j,
    chr2_D hU dir H0 H1 H2 hH0 hH1 hD0 hD1 hdet r hx k i j,
    chr2_D hU dir B0 B1 B2 hB0 hB1 hDB0 hDB1 hdetB r hx k i j]

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDFRegularity
