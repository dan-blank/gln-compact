import GaussianModel.Arakelov.GradedModules.SieveApproximation

noncomputable section
namespace Arakelov.Layers.Inner
open Finset Function Arakelov.Graded Arakelov.Graded.Mod Arakelov.Graded.Axes
open QuaternionForms (Gauge)
open scoped ENNReal

section
variable {G A Λ : Type} [AddCommGroup G] [Ring A] [Ring Λ] {𝒜 : Graded G A} {r m : ℕ} {x : 𝒜.Axes r} {a b : G} {S T : 𝒜.Mod Λ} {W : Set G}

structure Stable (𝒦 : Set (𝒜.Mod Λ)) : Prop where
  pi {ι : Type} [Finite ι] {U : ι → 𝒜.Mod Λ} : (∀ i, U i ∈ 𝒦) → Mod.pi U ∈ 𝒦
  twist {U} (e : G) : U ∈ 𝒦 → U.twist e ∈ 𝒦
  sub {U V} (φ : Hom U V) : (∀ a, Injective (φ a)) → V ∈ 𝒦 → U ∈ 𝒦
  quot {U V} (φ : Hom U V) : (∀ a, Surjective (φ a)) → U ∈ 𝒦 → V ∈ 𝒦

namespace Stable
variable {𝒦 : Set (𝒜.Mod Λ)} (h : Stable 𝒦) (k : T ∈ 𝒦)
include h k

theorem mod (I : T.Sub) : I.mod ∈ 𝒦 := h.sub I.incl (I.short · |>.injective) k

theorem quotient (I : T.Sub) : I.quot ∈ 𝒦 := h.quot I.proj (I.short · |>.surjective) k

theorem prod (j : S ∈ 𝒦) : T.prod S ∈ 𝒦 := h.quot (.prod (.eval (cond · T S) true) (.eval (cond · T S) false))
  (fun _ z => ⟨fun | true => z.1 | false => z.2, rfl⟩) (h.pi (Bool.forall_bool.2 ⟨j, k⟩))

end Stable

variable (μ : Gauge Λ) {f : A}

variable (T a b f) in
abbrev rank := μ (T.act a b f).range ⊥

theorem rank_one : rank a a T μ 1 = T.length μ a := congrArg (μ · ⊥) (LinearMap.range_eq_top.2 (T.bijective_act_one rfl).2)

end

end Arakelov.Layers.Inner
