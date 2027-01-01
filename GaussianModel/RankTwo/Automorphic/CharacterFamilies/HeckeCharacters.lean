import GaussianModel.RankTwo.Automorphic.Defs
import GaussianModel.Foundations.Hecke.Characters

noncomputable section
namespace Automorphic.Family
open NumberField Finset ComplexConjugate GaussianFoundations.Statement.Hecke Classical
open scoped nonZeroDivisors
variable {F : Type} [Field F] [NumberField F] {𝔮 : Place F}

open Algebra.GrothendieckGroup in
theorem exists_extend {A B : Type} [CommMonoid A] [CommMonoid B] [IsCancelMul B] (f : A →* B) (g : A →* Circle) (h : ∀ a b, f a = f b → g a = g b) :
    ∃ k : B →* Circle, ∀ a, k (f a) = g a := by
  have e {G : Type} [CommGroup G] (f : A →* G) (a) : lift f (of a) = f a := congr($(lift.symm_apply_apply f) a)
  obtain ⟨k, hk⟩ := GaussianFoundations.HeckeCharacters₂.exists_extend (lift (of.comp f)) (lift g) fun x m => by
    obtain ⟨⟨a, b⟩, s⟩ := (Localization.monoidOf ⊤).surj x
    obtain rfl : x = of a / of b.1 := eq_div_of_mul_eq' s
    simp only [MonoidHom.mem_ker, map_div, div_eq_one, e] at m ⊢
    exact h _ _ (of_injective m)
  exact ⟨k.comp of, fun a => by simpa only [e, MonoidHom.comp_apply] using hk (of a)⟩

abbrev Dual (G : Type) [CommGroup G] := AddChar (Additive G) ℂ

def Dual.hom {G : Type} [CommGroup G] [Finite G] (ξ : Dual G) : G →* Circle :=
  .mk' (fun a => ⟨ξ (.ofMul a), mem_sphere_zero_iff_norm.2 (ξ.norm_apply _)⟩) fun _ _ => Circle.ext (ξ.map_add_eq_mul ..)

theorem expect_hom {G : Type} [CommGroup G] [Finite G] (a : G) : univ.expect (fun ξ : Dual G => (ξ.hom a : ℂ)) = if a = 1 then 1 else 0 :=
  (AddChar.expect_apply_eq_ite (Additive.ofMul a)).trans (by simp)

theorem coprime_span_iff {a : 𝓞 F} : IsCoprime (.span {a}) 𝔮.asIdeal ↔ a ∉ 𝔮.asIdeal := by
  rw [isCoprime_comm, GaussianFoundations.HeckeCharacters₂.coprime_iff, Ideal.dvd_span_singleton]

end Automorphic.Family
