import Submission.Lib.ModTwoCech

-- Adapted from: here:o026

/-! # Comparing a Čech 2-cocycle to small singular cochains -/

open Set Convexity
open Submission.Lib.ModTwoCech

namespace Submission.Lib.SmallSingularCochain

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

abbrev Simplex (X : Type*) [TopologicalSpace X] (n : ℕ) :=
  C(StdSimplex ℝ (Fin (n + 1)), X)

noncomputable def reindex {m n : ℕ} (σ : Simplex X n) (a : Fin (m+1) → Fin (n+1)) :
    Simplex X m := σ.comp ⟨StdSimplex.map a, StdSimplex.continuous_map ℝ a⟩

noncomputable def vertex {n : ℕ} (σ : Simplex X n) (i : Fin (n+1)) := σ (.single i)

noncomputable def edge {n : ℕ} (σ : Simplex X n) (i j : Fin (n+1)) : Simplex X 1 :=
  reindex σ ![i,j]

noncomputable def triangle {n : ℕ} (σ : Simplex X n) (i j k : Fin (n+1)) : Simplex X 2 :=
  reindex σ ![i,j,k]

theorem vertex_reindex {m n : ℕ} (σ : Simplex X n) (a : Fin (m+1) → Fin (n+1)) (i) :
    vertex (reindex σ a) i = vertex σ (a i) := by
  simp [vertex, reindex, StdSimplex.map_single]

theorem edge_reindex {m n : ℕ} (σ : Simplex X n) (a : Fin (m+1) → Fin (n+1)) (i j) :
    edge (reindex σ a) i j = edge σ (a i) (a j) := by
  have h : a ∘ ![i,j] = ![a i,a j] := by ext k; fin_cases k <;> rfl
  ext x
  simp [edge, reindex, ← StdSimplex.map_comp, h]

/-- The singular coboundary of an edge assignment in characteristic two. -/
noncomputable def d₁ (F : Simplex X 1 → ZMod 2) (σ : Simplex X 2) :=
  F (edge σ 1 2) + F (edge σ 0 2) + F (edge σ 0 1)

noncomputable def d₂ (G : Simplex X 2 → ZMod 2) (σ : Simplex X 3) :=
  G (triangle σ 1 2 3) + G (triangle σ 0 2 3) +
    G (triangle σ 0 1 3) + G (triangle σ 0 1 2)

theorem d₂_d₁ (F : Simplex X 1 → ZMod 2) (σ : Simplex X 3) : d₂ (d₁ F) σ = 0 := by
  simp [d₂, d₁, triangle, edge_reindex]
  grind

def Carried (U : Cover X) {n : ℕ} (σ : Simplex X n) (i : Fin U.size) : Prop :=
  ∀ x, σ x ∈ U.patch i

theorem Carried.reindex {U : Cover X} {m n : ℕ} {σ : Simplex X n} {i}
    (h : Carried U σ i) (a : Fin (m+1) → Fin (n+1)) : Carried U (reindex σ a) i :=
  fun x => h (StdSimplex.map a x)

variable (U : Cover X)

noncomputable def label (x : X) : Fin U.size := (U.cover x).choose

noncomputable def carrier {n : ℕ} (σ : Simplex X n) : Fin U.size := open Classical in
  if h : ∃ i, Carried U σ i then h.choose else label U (vertex σ 0)

theorem carried_carrier {n : ℕ} {σ : Simplex X n} {i} (h : Carried U σ i) :
    Carried U σ (carrier U σ) := by
  simp only [carrier, dite_eq_left (show ∃ i, Carried U σ i from ⟨i, h⟩)]
  exact Classical.choose_spec _

variable (w : U.TwoCochain)

/-- Evaluate the Čech cocycle after appending the chosen chart through `x`. -/
noncomputable def A (i j : Fin U.size) (x : X) := w i j (label U x)

/-- A local singular edge cochain, using the chart chosen for the whole edge. -/
noncomputable def B (i : Fin U.size) (γ : Simplex X 1) :=
  A U w i (carrier U γ) (vertex γ 0) + A U w i (carrier U γ) (vertex γ 1)

/-- A representative on singular triangles contained in one patch. -/
noncomputable def singular (σ : Simplex X 2) : ZMod 2 := d₁ (B U w (carrier U σ)) σ

variable (hw : U.IsTwoCocycle w)
include hw

theorem dA (i j k : Fin U.size) (x : X) (hi : x ∈ U.patch i) (hj : x ∈ U.patch j)
    (hk : x ∈ U.patch k) : A U w j k x + A U w i j x + A U w i k x = w i j k := by
  have h := hw i j k (label U x) ⟨x, ⟨⟨⟨hi,hj⟩,hk⟩, (U.cover x).choose_spec⟩⟩
  dsimp [A]
  grind only

theorem diff_B (i j : Fin U.size) (γ : Simplex X 1)
    (hi : Carried U γ i) (hj : Carried U γ j) :
    B U w i γ + B U w j γ = A U w i j (vertex γ 0) + A U w i j (vertex γ 1) := by
  have hc := carried_carrier U hi
  have h (k : Fin 2) := dA U w hw i j (carrier U γ) (vertex γ k)
    (hi _) (hj _) (hc _)
  have h₀ := h 0
  have h₁ := h 1
  dsimp only [B]
  grind only

/-- A single chart containing the triangle computes its singular value. -/
theorem singular_eq (σ : Simplex X 2) {i} (hi : Carried U σ i) :
    singular U w σ = d₁ (B U w i) σ := by
  have hc := carried_carrier U hi
  have h (k l : Fin 3) := diff_B U w hw (carrier U σ) i (edge σ k l)
    (hc.reindex ![k,l]) (hi.reindex ![k,l])
  simp only [edge, vertex_reindex, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have h₀ := h 1 2
  have h₁ := h 0 2
  have h₂ := h 0 1
  dsimp only [singular, d₁, edge]
  grind only

theorem singular_cocycle (σ : Simplex X 3) {i} (hi : Carried U σ i) :
    d₂ (singular U w) σ = 0 := by
  have h (a b c : Fin 4) := singular_eq U w hw (triangle σ a b c) (hi.reindex ![a,b,c])
  simpa only [d₂, h] using d₂_d₁ (B U w i) σ

/-- A finite Čech primitive on the pullback gives a singular primitive on all
simplices small with respect to that refinement. -/
theorem singular_exact_on_refinement (f : C(Y, X)) (h : U.ExactOver w f) :
    ∃ (V : Cover Y) (L : Simplex Y 1 → ZMod 2),
      ∀ (σ : Simplex Y 2) i, Carried V σ i → singular U w (f.comp σ) = d₁ L σ := by
  obtain ⟨V, r, hr, b, hb⟩ := h
  let P (i : Fin V.size) (y : Y) :=
    A U w (r i) (r (label V y)) (f y) + b i (label V y)
  have hp (i j : Fin V.size) (y : Y) (hi : y ∈ V.patch i) (hj : y ∈ V.patch j) :
      P i y + P j y = A U w (r i) (r j) (f y) + b i j := by
    have hy : y ∈ V.patch (label V y) := (V.cover y).choose_spec
    have ha := dA U w hw (r i) (r j) (r (label V y)) (f y) (hr _ hi) (hr _ hj) (hr _ hy)
    have he := hb i j (label V y) ⟨y, ⟨hi,hj⟩, hy⟩
    dsimp only [P]
    grind only
  let L (i : Fin V.size) (γ : Simplex Y 1) :=
    B U w (r i) (f.comp γ) + P i (vertex γ 0) + P i (vertex γ 1)
  have hL (i j : Fin V.size) (γ : Simplex Y 1) (hi : Carried V γ i) (hj : Carried V γ j) :
      L i γ = L j γ := by
    have hB := diff_B U w hw (r i) (r j) (f.comp γ) (fun z => hr _ (hi z)) (fun z => hr _ (hj z))
    have h₀ := hp i j (vertex γ 0) (hi _) (hj _)
    have h₁ := hp i j (vertex γ 1) (hi _) (hj _)
    change _ = A U w (r i) (r j) (f (vertex γ 0)) + A U w (r i) (r j) (f (vertex γ 1)) at hB
    dsimp only [L]
    grind only
  refine ⟨V, fun γ => L (carrier V γ) γ, fun σ i hi => ?_⟩
  have hri : Carried U (f.comp σ) (r i) := fun z => hr i (hi z)
  rw [singular_eq U w hw _ hri]
  have hΓ (k l : Fin 3) :=
    let h : Carried V (edge σ k l) i := hi.reindex ![k,l]
    hL _ i _ (carried_carrier V h) h
  have hcomp (k l : Fin 3) : edge (f.comp σ) k l = f.comp (edge σ k l) := rfl
  simp only [d₁, hΓ, L, hcomp]
  simp only [edge, vertex_reindex, Matrix.cons_val_zero, Matrix.cons_val_one]
  grind only

omit hw

private noncomputable def prism {n : ℕ} (H : C(unitInterval × X, Y)) (γ : Simplex X 1)
    (a b : Fin (n+1) → Fin 2) : Simplex Y n :=
  H.comp (((StdSimplex.homeomorphI : C(_, unitInterval)).comp ⟨_, StdSimplex.continuous_map ℝ a⟩).prodMk
    (γ.comp ⟨_, StdSimplex.continuous_map ℝ b⟩))

private theorem edge_prism {n : ℕ} (H : C(unitInterval × X, Y)) (γ : Simplex X 1)
    (a b : Fin (n+1) → Fin 2) (i j) :
    edge (prism H γ a b) i j = prism H γ ![a i,a j] ![b i,b j] := by
  have comp (f : Fin (n+1) → Fin 2) : f ∘ ![i,j] = ![f i,f j] := by ext k; fin_cases k <;> rfl
  ext x
  simp [edge, prism, reindex, ← StdSimplex.map_comp, comp]

/-- A contracting homotopy gives an explicit primitive of a singular 1-cocycle. -/
theorem primitive_on_contractible [ContractibleSpace X] (F : Simplex X 1 → ZMod 2)
    (hF : ∀ σ, d₁ F σ = 0) :
    ∃ f : X → ZMod 2, ∀ γ, F γ = f (vertex γ 0) + f (vertex γ 1) := by
  classical
  obtain ⟨c, ⟨H⟩⟩ := id_nullhomotopic X
  let slide (x : X) : Simplex X 1 :=
    H.toContinuousMap.comp ((StdSimplex.homeomorphI : C(_, unitInterval)).prodMk (.const _ x))
  let G := H.toContinuousMap
  refine ⟨fun x => F (slide x), fun γ => ?_⟩
  have hvector : ![(0 : Fin 2),1] = id := by ext k; fin_cases k <;> rfl
  have hconst (i : Fin 2) : ![i,i] = (fun _ : Fin 2 => i) := by ext k; fin_cases k <;> rfl
  have hfront : prism G γ (fun _ => 0) id = γ := by
    ext x
    change H (StdSimplex.homeomorphI ((StdSimplex.map (fun _ => 0)) x), γ (StdSimplex.map id x)) = γ x
    simp [StdSimplex.map_const]
  have hback : prism G γ (fun _ => 1) id = ContinuousMap.const _ c := by
    ext x
    change H (StdSimplex.homeomorphI ((StdSimplex.map (fun _ => 1)) x), γ (StdSimplex.map id x)) = c
    simp [StdSimplex.map_const]
  have hside (i : Fin 2) : prism G γ id (fun _ => i) = slide (vertex γ i) := by
    ext x
    simp [prism, slide, G, vertex, StdSimplex.map_const]
  have edge_const (i j : Fin 3) : edge (ContinuousMap.const _ c : Simplex X 2) i j =
      ContinuousMap.const _ c := rfl
  have hnull := hF (ContinuousMap.const _ c)
  simp only [d₁, edge_const] at hnull
  have h₁ := hF (prism G γ ![0,0,1] ![0,1,1])
  have h₂ := hF (prism G γ ![0,1,1] ![0,0,1])
  simp only [d₁, edge_prism, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h₁ h₂
  change F (prism G γ ![0,1] ![1,1]) + F (prism G γ ![0,1] ![0,1]) + F (prism G γ ![0,0] ![0,1]) = 0 at h₁
  change F (prism G γ ![1,1] ![0,1]) + F (prism G γ ![0,1] ![0,1]) + F (prism G γ ![0,1] ![0,0]) = 0 at h₂
  simp only [hvector, hconst, hfront, hback, hside] at h₁ h₂
  grind only

include hw

private theorem patch_primitive (hgood : U.IsGood) (L : Simplex X 1 → ZMod 2)
    (hex : ∀ (σ : Simplex X 2) i, Carried U σ i → singular U w σ = d₁ L σ)
    (i : Fin U.size) :
    ∃ f : X → ZMod 2, ∀ γ, Carried U γ i →
      B U w i γ + L γ = f (vertex γ 0) + f (vertex γ 1) := by
  classical
  by_cases hi : (U.patch i).Nonempty
  · have hpatch : (⋂ j ∈ ({i} : Finset (Fin U.size)), U.patch j) = U.patch i := by simp
    have : ContractibleSpace (U.patch i) := hpatch ▸
      hgood {i} (Finset.singleton_nonempty i) (hpatch ▸ hi)
    let inc : C(U.patch i, X) := ⟨Subtype.val, continuous_subtype_val⟩
    let F (η : Simplex (U.patch i) 1) := B U w i (inc.comp η) + L (inc.comp η)
    have hF (σ : Simplex (U.patch i) 2) : d₁ F σ = 0 := by
      have hc : Carried U (inc.comp σ) i := fun z => (σ z).property
      have h := (singular_eq U w hw _ hc).symm.trans (hex _ i hc)
      have hcomp (j k : Fin 3) : edge (inc.comp σ) j k = inc.comp (edge σ j k) := rfl
      simp only [d₁, hcomp] at h
      dsimp only [d₁, F]
      grind only
    obtain ⟨f, hf⟩ := primitive_on_contractible F hF
    refine ⟨fun x => if hx : x ∈ U.patch i then f ⟨x,hx⟩ else 0, fun γ hγ => ?_⟩
    let η : Simplex (U.patch i) 1 := ⟨fun x => ⟨γ x, hγ x⟩, γ.continuous.subtype_mk _⟩
    have hinc : inc.comp η = γ := by ext; rfl
    specialize hf η
    dsimp only [F] at hf
    rw [hinc] at hf
    have hv (k : Fin 2) : vertex γ k ∈ U.patch i := hγ _
    dsimp only
    rw [dite_eq_left (hv 0), dite_eq_left (hv 1)]
    exact hf
  · exact ⟨fun _ => 0, fun γ hγ => False.elim (hi ⟨vertex γ 0, hγ _⟩)⟩

/-- A singular primitive on the triangles carried by a good cover already gives
a Čech primitive on the same cover. -/
theorem coboundary_of_singular_exact (hgood : U.IsGood) (L : Simplex X 1 → ZMod 2)
    (hex : ∀ (σ : Simplex X 2) i, Carried U σ i → singular U w σ = d₁ L σ) :
    U.IsCoboundary w := by
  classical
  choose f hf using patch_primitive U w hw hgood L hex
  let D (i j : Fin U.size) (x : X) := A U w i j x + f i x + f j x
  have hD (i j : Fin U.size) (x y : X) (hx : x ∈ U.patch i ∩ U.patch j)
      (hy : y ∈ U.patch i ∩ U.patch j) : D i j x = D i j y := by
    have hpair : (⋂ k ∈ ({i,j} : Finset (Fin U.size)), U.patch k) = U.patch i ∩ U.patch j := by
      simp
    have : ContractibleSpace (U.patch i ∩ U.patch j : Set X) := hpair ▸
      hgood {i,j} (Finset.insert_nonempty _ _) (hpair ▸ ⟨x,hx⟩)
    let p := PathConnectedSpace.somePath (⟨x,hx⟩ : (U.patch i ∩ U.patch j : Set X)) ⟨y,hy⟩
    let γ : Simplex X 1 := ⟨fun z => (p (StdSimplex.homeomorphI z)).val,
      continuous_subtype_val.comp (p.continuous.comp StdSimplex.homeomorphI.continuous)⟩
    have hγ (z) : γ z ∈ U.patch i ∩ U.patch j := (p _).property
    have h₀ : vertex γ 0 = x := by simp [vertex, γ, p]
    have h₁ : vertex γ 1 = y := by simp [vertex, γ, p]
    have ha := diff_B U w hw i j γ (fun z => (hγ z).1) (fun z => (hγ z).2)
    have hi := hf i γ (fun z => (hγ z).1)
    have hj := hf j γ (fun z => (hγ z).2)
    rw [h₀, h₁] at ha hi hj
    dsimp only [D]
    grind only
  let b (i j : Fin U.size) : ZMod 2 :=
    if h : (U.patch i ∩ U.patch j).Nonempty then D i j h.choose else 0
  have hb (i j : Fin U.size) (x) (hx : x ∈ U.patch i ∩ U.patch j) : b i j = D i j x := by
    let h : (U.patch i ∩ U.patch j).Nonempty := ⟨x,hx⟩
    simpa only [b, dite_eq_left h] using hD i j h.choose x h.choose_spec hx
  refine ⟨b, fun i j k ⟨x, ⟨hi,hj⟩, hk⟩ => ?_⟩
  rw [hb j k x ⟨hj,hk⟩, hb i j x ⟨hi,hj⟩, hb i k x ⟨hi,hk⟩]
  have ha := dA U w hw i j k x hi hj hk
  dsimp only [D]
  grind only

end Submission.Lib.SmallSingularCochain
