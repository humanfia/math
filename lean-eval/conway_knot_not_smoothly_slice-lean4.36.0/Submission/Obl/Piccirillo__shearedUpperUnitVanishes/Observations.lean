-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Observations.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColoredJoin

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle

open Matrix
open scoped Classical Kronecker
noncomputable section
attribute [local instance] finiteGen fiberFinite Wiring.finiteLift

variable {B C E : Type}

/-- Colors on the two inputs determine the whole seam extension and the
prescribed output colors. -/
structure EffectiveWiring (G : Wiring B C E) : Prop where
  unique : ∀ {φ} (t u : G.Lift φ), G.left t = G.left u → G.right t = G.right u → t = u
  outer : ∀ {φ ψ} (t : G.Lift φ) (u : G.Lift ψ), G.left t = G.left u → G.right t = G.right u → φ = ψ

/-- The entries of a wholly colored piece are read from its complete list of
crossing bits and local corner colors. Each nonzero entry keeps those colors. -/
structure Observation (X : ColorBundle B) (D : X.Hom X) where
  Data : Type
  encode : ∀ φ, X.Fiber φ → Data
  value : Data → Data → ℂ
  hom : Data → ℤ
  degree : ∀ φ (z : X.Fiber φ), hom (encode φ z) = X.h z.val
  injective : ∀ φ, Function.Injective (encode φ)
  recovers : ∀ {φ ψ} (z : X.Fiber φ) (a : X.Fiber ψ), encode φ z = encode ψ a → φ = ψ
  supported : ∀ {φ ψ} (z : X.Fiber φ) (a : X.Fiber ψ), value (encode φ z) (encode ψ a) ≠ 0 → φ = ψ
  entry : ∀ φ (z a : X.Fiber φ), D φ z a = value (encode φ z) (encode φ a)

namespace Observation
variable {G : Wiring B C E} {X : ColorBundle B} {Y : ColorBundle C}
  {D : X.Hom X} {T : Y.Hom Y} (x : Observation X D) (y : Observation Y T)

def delta {I : Type} (i j : I) : ℂ := if i = j then 1 else 0

theorem delta_encode {φ : B → Bool} (z a : X.Fiber φ) : delta (x.encode φ z) (x.encode φ a) = ident X φ z a := by
  change _ = (1 : Matrix (X.Fiber φ) (X.Fiber φ) ℂ) z a
  simp [delta,Matrix.one_apply,(x.injective φ).eq_iff]

/-- The Koszul sum on the two lists of colored crossing data. -/
def sumValue (z a : x.Data × y.Data) : ℂ :=
  x.value z.1 a.1 * delta z.2 a.2 +
    (if z.1 = a.1 then paritySign (x.hom z.1) else 0) * y.value z.2 a.2

def coordinates {φ : E → Bool} (t : Joint G X Y φ) : x.Data × y.Data :=
  (x.encode (G.left t.1) t.2.1,y.encode (G.right t.1) t.2.2)

private theorem joint_support {φ ψ : E → Bool} (t : Joint G X Y φ) (u : Joint G X Y ψ)
    (ne : sumValue x y (coordinates x y t) (coordinates x y u) ≠ 0) :
    G.left t.1 = G.left u.1 ∧ G.right t.1 = G.right u.1 := by
  simp only [sumValue,coordinates] at ne
  by_cases l : x.value (x.encode _ t.2.1) (x.encode _ u.2.1) *
      delta (y.encode _ t.2.2) (y.encode _ u.2.2) = 0
  · rw [l,zero_add] at ne
    obtain ⟨hn,hr⟩ := mul_ne_zero_iff.mp ne
    have he : x.encode _ t.2.1 = x.encode _ u.2.1 := by
      by_contra h; exact hn (ite_eq_right h)
    exact ⟨x.recovers _ _ he,y.supported _ _ hr⟩
  · obtain ⟨hl,hn⟩ := mul_ne_zero_iff.mp l
    have he : y.encode _ t.2.2 = y.encode _ u.2.2 := by
      by_contra h; exact hn (ite_eq_right h)
    exact ⟨x.supported _ _ hl,y.recovers _ _ he⟩

private theorem joint_injective (eff : EffectiveWiring G) (φ : E → Bool) :
    Function.Injective (coordinates x y (G := G) (φ := φ)) := by
  rintro ⟨θ,i,j⟩ ⟨η,a,b⟩ h
  have hi := congrArg Prod.fst h
  have hj := congrArg Prod.snd h
  obtain rfl := eff.unique θ η (x.recovers i a hi) (y.recovers j b hj)
  obtain rfl := x.injective _ hi
  obtain rfl := y.injective _ hj
  rfl

private theorem joint_entries (eff : EffectiveWiring G) {φ : E → Bool}
    (t u : Joint G X Y φ) :
    jointMap G D (ident Y) φ t u + jointMap G (parity X) T φ t u =
      sumValue x y (coordinates x y t) (coordinates x y u) := by
  obtain ⟨θ,i,j⟩ := t
  obtain ⟨η,a,b⟩ := u
  by_cases h : θ = η
  · subst η
    simp only [jointMap,Matrix.blockDiagonal'_apply_eq,Matrix.kronecker_apply,x.entry,y.entry,
      sumValue,coordinates,y.delta_encode,(x.injective _).eq_iff,x.degree]
    by_cases e : i = a
    · subst a; simp [parity]
    · simp [parity,e]
  · have hn : sumValue x y (coordinates x y (⟨θ,i,j⟩ : Joint G X Y φ)) (coordinates x y ⟨η,a,b⟩) = 0 := by
      by_contra hn
      obtain ⟨hl,hr⟩ := joint_support x y _ _ hn
      exact h (eff.unique θ η hl hr)
    simp only [jointMap,Matrix.blockDiagonal'_apply_ne _ _ _ h,hn,zero_add]

variable (F : Charts G) (eff : EffectiveWiring G)

/-- The observation of a glued generator is the pair of observations of
its two factors. No intermediate colors have to be retained. -/
def sew : Observation (F.joined X Y) (Frame.sewColor F D T) where
  Data := x.Data × y.Data
  encode φ z := coordinates x y (F.splitColors X Y φ z)
  value := sumValue x y
  hom t := x.hom t.1 + y.hom t.2
  degree φ z := by
    change x.hom (x.encode _ _) + y.hom (y.encode _ _) = _
    rw [x.degree,y.degree]
    rfl
  injective φ := (joint_injective x y eff φ).comp (F.splitColors X Y φ).injective
  recovers := by
    intro φ ψ z a eq
    let i := F.splitColors X Y φ z
    let j := F.splitColors X Y ψ a
    exact eff.outer i.1 j.1 (x.recovers i.2.1 j.2.1 (congrArg Prod.fst eq))
      (y.recovers i.2.2 j.2.2 (congrArg Prod.snd eq))
  supported := by
    intro φ ψ z a hn
    obtain ⟨hl,hr⟩ := joint_support x y (F.splitColors X Y φ z) (F.splitColors X Y ψ a) hn
    exact eff.outer _ _ hl hr
  entry φ z a := by
    simp only [Frame.sewColor,Pi.add_apply,F.color_map]
    exact joint_entries x y eff _ _

end Observation
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle
