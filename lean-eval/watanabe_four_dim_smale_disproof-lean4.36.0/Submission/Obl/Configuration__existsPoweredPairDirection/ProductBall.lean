import Submission.Obl.Configuration__existsPoweredPairDirection.BallFilling

/-! The boundary of a product of two closed balls has two pieces. The maximum
norm on the product identifies their union with a single sphere. -/

namespace Submission.Obl.Configuration__existsPoweredPairDirection

open Set Function Metric Topology

noncomputable section

/-- Paste maps on two compact parameter spaces, using their embeddings into a
common Hausdorff space and agreement at every overlap. -/
theorem glue_compact_pair {A B X Y : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [CompactSpace B] [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    (i : C(A, X)) (j : C(B, X)) (hi : Injective i) (hj : Injective j)
    (cover : ∀ x, x ∈ range i ∨ x ∈ range j)
    (f : C(A, Y)) (g : C(B, Y)) (agree : ∀ a b, i a = j b → f a = g b) :
    ∃ p : C(X, Y), (∀ a, p (i a) = f a) ∧ ∀ b, p (j b) = g b := by
  let q : C(A ⊕ B, X) := ⟨Sum.elim i j, i.continuous.sumElim j.continuous⟩
  let v : C(A ⊕ B, Y) := ⟨Sum.elim f g, f.continuous.sumElim g.continuous⟩
  have hq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous (by
    intro x
    rcases cover x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨.inl a, rfl⟩
    · exact ⟨.inr b, rfl⟩)
  have hv : FactorsThrough v q := by
    rintro (a|b) (a'|b') he
    · exact congrArg f (hi he)
    · exact agree a b' he
    · exact (agree a' b he.symm).symm
    · exact congrArg g (hj he)
  exact ⟨hq.lift v hv, fun a ↦ DFunLike.congr_fun (hq.lift_comp v hv) (.inl a),
    fun b ↦ DFunLike.congr_fun (hq.lift_comp v hv) (.inr b)⟩

variable {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]

def ballPair (u : BallOf V) (v : BallOf W) : BallOf (V × W) :=
  ⟨(u.val,v.val), mem_closedBall_zero_iff.mpr <| max_le (mem_closedBall_zero_iff.mp u.prop)
    (mem_closedBall_zero_iff.mp v.prop)⟩

private def productLeft : C(SphereOf V × BallOf W, SphereOf (V × W)) where
  toFun z := ⟨(z.1.val,z.2.val), mem_sphere_zero_iff_norm.mpr (by
    rw [Prod.norm_def, mem_sphere_zero_iff_norm.mp z.1.prop]
    exact max_eq_left (mem_closedBall_zero_iff.mp z.2.prop))⟩
  continuous_toFun := by fun_prop

private def productRight : C(BallOf V × SphereOf W, SphereOf (V × W)) where
  toFun z := ⟨(z.1.val,z.2.val), mem_sphere_zero_iff_norm.mpr (by
    rw [Prod.norm_def, mem_sphere_zero_iff_norm.mp z.2.prop]
    exact max_eq_right (mem_closedBall_zero_iff.mp z.1.prop))⟩
  continuous_toFun := by fun_prop

variable [NormedSpace ℝ V] [NormedSpace ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- Fill the product ball after taking one common positive power of both
prescribed boundary maps. -/
theorem fill_product_ball (h : SpherePowerNull) (n : ℕ) (hn : 6 ≤ n)
    (hd : Module.finrank ℝ (V × W) = n + 1)
    (f : C(SphereOf V × BallOf W, QuatSphere)) (g : C(BallOf V × SphereOf W, QuatSphere))
    (agree : ∀ a u, f (a, ballIncl u) = g (ballIncl a, u)) :
    ∃ k : ℕ, 0 < k ∧ ∃ p : C(BallOf V × BallOf W, QuatSphere),
      (∀ a u, p (ballIncl a,u) = f (a,u) ^ k) ∧ ∀ a u, p (a,ballIncl u) = g (a,u) ^ k := by
  let i := productLeft (V := V) (W := W)
  let j := productRight (V := V) (W := W)
  have inj {S : Set V} {T : Set W} {a b : S × T}
      (he : (a.1.val,a.2.val) = (b.1.val,b.2.val)) : a = b :=
    Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  have cover (x : SphereOf (V × W)) : x ∈ range i ∨ x ∈ range j := by
    have hx := mem_sphere_zero_iff_norm.mp x.prop
    rw [Prod.norm_def, max_eq_iff] at hx
    rcases hx with ⟨h1,h2⟩ | ⟨h2,h1⟩
    · exact Or.inl ⟨(⟨_,mem_sphere_zero_iff_norm.mpr h1⟩,
        ⟨_,mem_closedBall_zero_iff.mpr (h2.trans_eq h1)⟩), Subtype.ext rfl⟩
    · exact Or.inr ⟨(⟨_,mem_closedBall_zero_iff.mpr (h1.trans_eq h2)⟩,
        ⟨_,mem_sphere_zero_iff_norm.mpr h2⟩), Subtype.ext rfl⟩
  obtain ⟨b,bl,br⟩ := glue_compact_pair i j (fun _ _ he ↦ inj (congrArg Subtype.val he))
    (fun _ _ he ↦ inj (congrArg Subtype.val he)) cover f g (by
      rintro ⟨a,v⟩ ⟨c,u⟩ he
      have hh := congrArg Subtype.val he
      have h1 : ballIncl a = c := Subtype.ext (congrArg Prod.fst hh)
      have h2 : v = ballIncl u := Subtype.ext (congrArg Prod.snd hh)
      subst c v
      exact agree a u)
  obtain ⟨k,hk,p,hp⟩ := fill_ball_of_spherePowerNull h n hn hd b
  let ψ : C(BallOf V × BallOf W, BallOf (V × W)) :=
    ⟨fun z ↦ ballPair z.1 z.2, by unfold ballPair; fun_prop⟩
  exact ⟨k,hk,p.comp ψ,fun a u ↦ (hp (i (a,u))).trans (congrArg (· ^ k) (bl (a,u))),
    fun a u ↦ (hp (j (a,u))).trans (congrArg (· ^ k) (br (a,u)))⟩

end

end Submission.Obl.Configuration__existsPoweredPairDirection
