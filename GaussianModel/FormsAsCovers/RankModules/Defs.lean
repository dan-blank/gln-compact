import GaussianModel.FormsAsCovers.SheavesAsTuples.GradingAction

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub
open GaussianFoundations.Galois (SitedFieldEmbedding)

def off {L : Lin} [Sited L] (A : Set (Op L)) (T : Set Site) : Set (Op L) := {a | a ∈ A ∧ Lies Tᶜ a}

def SameGraded {L : Lin} [Ranked L] {ι : Type} [Fintype ι] (a : ι → Op L) (η : ℝ) (n : ℕ) (X X' : ℕ → L.Sub Unit) : Prop :=
  ∃ (G : Grading ∅ (X n)) (G' : Grading ∅ (X' n)), G.n = n ∧ G'.n = n ∧ G.step = X ∧ G'.step = X' ∧
    NearIso η G.total G'.total (fun i => G.gr (a i)) fun i => G'.gr (a i)

def own {k : Lin} [Tensor k] [Complete k] [Products k] (M : Mod k) : Subring (Op k) := M.ring ⊓ lying (Op k) M.sites

structure Kron (k : Lin) [Tensor k] [Complete k] [Products k] (ι : Type) extends Mod k where
  spare : Set Site
  spare_countable : spare.Countable
  disjoint : Disjoint sites spare
  letter : ι → Op k
  letter_mem (i) : letter i ∈ ring
  letter_lies (i) : Lies (sites ∪ spare) (letter i)
  p : Op k
  q : Op k
  p_mem : p ∈ own toMod
  q_mem : q ∈ own toMod
  p_idem : p * p = p
  q_idem : q * q = q
  l : ℝ
  l_mem : l ∈ Set.Icc 0 4

namespace Kron
variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {ι : Type} (M : Kron k ι) (j : SitedFieldEmbedding k L)

def tilt (X : L.Sub Unit) : ℝ := rk (img (up j M.q) X) - M.l * rk (img (up j M.p) X)

structure Rational (X : k.Sub Unit) : Prop where
  definable : Definable (off M.ring M.spare) X
  keeps {a} : a ∈ own M.toMod → Keeps a X

structure IsShadow (W : Set Site) (P : L.Sub Unit) (Y : k.Sub Unit) : Prop extends M.Rational Y where
  countable : W.Countable
  apart : Disjoint (M.sites ∪ M.spare) W
  lies : On (M.sites ∪ W) Y
  rk_eq : rk Y = rk P
  tilt_eq : M.tilt j (j Y) = M.tilt j P
  le {C} : Definable (off M.ring W) C → rk (P ⊓ j C) ≤ rk (Y ⊓ C)

structure Shadows (W : Set Site) (P : L.Sub Unit) (Y : k.Sub Unit) : Prop where
  countable : W.Countable
  apart : Disjoint (M.sites ∪ M.spare) W
  lies : On (M.sites ∪ W) Y
  rk_eq : rk Y = rk P
  tilt_eq : M.tilt j (j Y) = M.tilt j P
  le {C} : Definable (off M.ring W) C → rk (P ⊓ j C) ≤ rk (Y ⊓ C)

structure Tight (P : L.Sub Unit) (ρ : ℝ) (X : L.Sub Unit) : Prop where
  near : ∃ D, Definable (off (M.naturalOrOffSiteOperators j) M.spare) D ∧ dist X (P ⊓ D) ≤ ρ
  keeps {a} : a ∈ own M.toMod → exc (img (up j a) X) X ≤ ρ
  tilt : M.tilt j X ≤ ρ

variable {Γ : Type*} [Preorder Γ]

def Rounds (κ : Γ → L.Sub Unit) (𝒮 : Set Γ) (X : L.Sub Unit) : Prop :=
  ∀ ⦃ρ ρ' : ℝ⦄, (∀ a ∈ own M.toMod, exc (img (up j a) X) X ≤ ρ) → ρ < ρ' → ∀ C ∈ 𝒮, ∃ B ∈ 𝒮, B ≤ C ∧
    exc (img (up j M.p) X) (img (up j M.p) (κ B)) ≤ exc (img (up j M.p) X) (img (up j M.p) (κ C)) + ρ' ∧
    exc (img (up j M.q) (κ B)) (img (up j M.q) X) ≤ ρ'

end Kron
end FormsAsCovers.Labels
