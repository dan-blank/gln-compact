import Mathlib

noncomputable section

open scoped NumberField NNReal Matrix MatrixGroups
open IsDedekindDomain

namespace MainClauses.ShtukasOverIntegers

universe u

abbrev Forms (K : Type*) [Field K] (n : ℕ) := Module.Dual K (Fin n → K)

structure JetFiltration (K : Type*) [Field K] [CharZero K] (n : ℕ) where
  W : ℕ → Submodule K (Forms K n)
  antitone : Antitone W
  W_zero : W 0 = ⊤
  eventually_bot : ∃ N, ∀ j, N ≤ j → W j = ⊥

namespace JetFiltration

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

def steps (U : Submodule K (Forms K n)) : ℕ → Submodule K (Forms K n)
  | 0 => ⊤
  | 1 => U
  | _ + 2 => ⊥

def ofSubspace (U : Submodule K (Forms K n)) : JetFiltration K n where
  W := steps U
  antitone := antitone_nat_of_succ_le fun j =>
    match j with
    | 0 => le_top
    | 1 => bot_le
    | _ + 2 => bot_le
  W_zero := rfl
  eventually_bot := ⟨2, fun j hj => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rfl⟩

instance instZero : Zero (JetFiltration K n) := ⟨ofSubspace ⊥⟩

end JetFiltration

abbrev PositiveReals := {μ : ℝ // 0 < μ}

structure CutsIntoBands {X : Type*} [Zero X] (C : Finset PositiveReals) (T : PositiveReals → X) : Prop where
  const : ∀ μ ν, (∀ x ∈ C, x < μ ↔ x < ν) → T μ = T ν
  below : ∀ μ, (∀ x ∈ C, μ ≤ x) → T μ = 0
  above : ∀ μ, (∀ x ∈ C, x < μ) → T μ = 0

structure BandFunction (K : Type*) [Field K] [CharZero K] (n : ℕ) where
  T : PositiveReals → JetFiltration K n
  bands : ∃ C, CutsIntoBands C T

namespace BandFunction

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

instance instZero : Zero (BandFunction K n) :=
  ⟨⟨fun _ => 0, ∅, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩

end BandFunction

abbrev Qbar := AlgebraicClosure ℚ

abbrev Adele := NumberField.AdeleRing (𝓞 ℚ) ℚ

variable {n : ℕ}

structure FramedDatum (n : ℕ) where
  g : GL (Fin n) Adele
  T : BandFunction Qbar n

end MainClauses.ShtukasOverIntegers
