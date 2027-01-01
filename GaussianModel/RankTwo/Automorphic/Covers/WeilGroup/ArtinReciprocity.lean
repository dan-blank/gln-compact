import GaussianModel.RankTwo.Automorphic.Covers.Characters
import GaussianModel.RankTwo.BaseField.RayClass.LargerCovers
import GaussianModel.RankTwo.BaseField.RayClass.Existence
import GaussianModel.Foundations.Hecke.Characters

noncomputable section
namespace Automorphic.Tower
open GaussianFoundations GaussianFoundations.Integers Filter Topology RayClassTheory
open GaussianFoundations.Ideles (DegOne primeClass)
open Maass.Legs hiding Splits
variable {L : Lin} [World L] [Sheaves L] [Places L] {F : Type} [Field F] [NumberField F] {Θ : Integers.Theta L} {Y Z A : Flow} {div : Place F → L.Div}
  {X : Type} {K : Cover Θ Y} {N : Cover Θ Z}

variable (div K) in
def Values {G : Subgroup Y} (φ : G → X) (c : Place F → X) : Prop := ∀ᶠ x in likely Θ.primes, ∀ 𝔭, Selects Θ.primes div x.1 x.2 𝔭 →
  ∀ u ∈ K.act.periods x.2, Y.pos u = Real.log (pnorm 𝔭) → ∃ h : u ∈ G, φ ⟨u, h⟩ = c 𝔭

def restrict (f : Y →ₜ* Z) (S : Subgroup Z) : S.comap f.1 →ₜ* S := ⟨f.1.subgroupComap S, ((map_continuous f).comp continuous_subtype_val).subtype_mk _⟩

theorem Values.comap {S : Subgroup Z} {φ : S → X} {c f} (h : Values div N φ c) (r : Restricts K N f) : Values div K (φ ∘ restrict f S) c :=
  Eventually.mono h fun _ h 𝔭 s u per p => h 𝔭 s _ (r.periods per) ((r.pos_eq u).trans p)

variable [HasCopies L] (fields : HasNumberFields Θ) (P : RayClassTheory.Part div N) {n : ℕ} (C : IdeleCode div n)
include fields C

variable (div K) in
def Sees (G : Subgroup Y) (n : ℕ) : Prop := ∃ (A : Flow) (q : Ideles.Onto F A) (a : G →ₜ* A),
  A.Lie ∧ (∀ c, q.map c = 1 → c ∈ Ideles.U F n) ∧ Values div K a fun 𝔭 => q.map (primeClass 𝔭)

end Automorphic.Tower
