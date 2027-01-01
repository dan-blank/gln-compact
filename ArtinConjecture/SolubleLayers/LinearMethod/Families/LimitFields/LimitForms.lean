import ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.Rings
import ArtinConjecture.SolubleLayers.LinearMethod.LimitField
noncomputable section
namespace ArtinSoluble.L.Fam
open Filter Topology Ultra Polynomial
open Z (Form IsFieldSeq IsSetSeq almostAll)
variable {p : ℕ} [Fact p.Prime] (B : Base p) (W : Basic)

class IsIso : Prop where
  out : ∀ z : ℂ_[p], z ∈ B.ι.range ↔ ∃ x : PadicAlgCl p, z = x

def type (t : Bool) : Set GQ := {g | B.side (ofAbsGaloisRat p g) = t}

def Crit (t : Bool) (k : GQ → ℤ) : Prop := (∀ g ∈ type B t, W.top < k g) ∧ ∀ g ∉ type B t, k g ≤ -W.top

def HasWt (G : Subgroup GQ) (χ : GQ → ℂ_[p]) (k : GQ → ℤ) : Prop :=
  ∃ α : Form, α.G = G ∧ α.IsPadicAvatar B.ι χ ∧ ∀ g, α.wt g = {k g}

structure IsBasic (π : Form) : Prop where
  le_E : π.G ≤ B.E
  le_E₀ : π.G ≤ B.F₀.fixingSubgroup
  rank : π.N = W.N
  wt : ∀ g, π.wt g = W.weights

def ToralAt (π : Form) (v : QPlace) (e : ℕ) : Prop :=
  ∃ V, π.IsPar (π.pl v) V ∧ V.N = 0 ∧ (∀ w, (V.ρ w).IsDiag) ∧ ∀ w, LocalCorrespondence.LF.deg w = 0 → V.ρ w ^ e = 1

def IsCC (π : Form) (ω : GQ → ℂ_[p]) : Prop :=
  Z.IsChar π.G Set.univ ω ∧ ∀ᶠ v in almostAll, ∀ φ, Z.IsFrob π.G v φ → ω φ = -(π.H B.ι v).coeff π.N

def decompositionEmbedding₂ (g : GQ) (s : PadicAbsoluteGaloisGroup₂ p) : GQ := g⁻¹ * toAbsoluteGalois p (B.dec₀ s) * g

def twist (π : Form) (χ : GQ → ℂ_[p]) : Form := @Classical.epsilon _ ⟨π⟩ (π.IsTwist B.ι χ)

variable (p) in
def IsLev (G : Subgroup GQ) (S : Set QPlace) : Prop := Z.IsFinitePlaceSet G S ∧ ∀ v : QPlace, v.char = p → v ∈ S

variable (L : LimitField p) (π : ℕ → Form)

structure IsLim (S₀ : Set (Place p)) (C : Coef p) : Prop where
  field : IsFieldSeq L.toSubgroup fun m => (π m).G
  basic : ∀ᶠ m in NatHyperfilter, IsBasic B W (π m)
  level : IsLevel L.toSubgroup S₀
  unr : ∀ v, Place.ofSeq p v ∉ S₀ → ∀ᶠ m in NatHyperfilter, (π m).Unr (v m)
  rat : ∀ v, Place.ofSeq p v ∉ S₀ → ∀ᶠ m in NatHyperfilter, ∀ i, ((π m).H B.ι (v m)).coeff i ∈ C.IntegersInComplexPadic
  toral : ∃ e : ℕ, ∀ᶠ m in NatHyperfilter, ∀ v, ToralAt (π m) v (p ^ e)
  proP : ∃ N : OpenSubgroup GQ, ∀ᶠ m in NatHyperfilter, ∀ ω, IsCC B (π m) ω → ∀ g ∈ (π m).G, g ∈ N → ‖ω g - 1‖ < 1

abbrev Ch : Type := L.toSubgroup →ₜ* ℂ_[p]ˣ

variable {L}

structure IsLift (χ : Ch L) (χ' : ℕ → GQ → ℂ_[p]) (k : GQ → ℤ) : Prop where
  lim : ∀ s (h : ofSeq p s ∈ L.toSubgroup), Tendsto (fun m => χ' m (s m)) NatHyperfilter (𝓝 (χ ⟨_, h⟩))
  alg : ∀ G, IsFieldSeq L.toSubgroup G → ∀ᶠ m in NatHyperfilter, HasWt B (G m) (χ' m) k
  pow : ∃ n : ℕ, 0 < n ∧ ∀ G, IsFieldSeq L.toSubgroup G → ∀ᶠ m in NatHyperfilter, ∀ x : L.toSubgroup, toAbsoluteGalois p x ∈ G m →
    χ' m (toAbsoluteGalois p x) ^ n = (χ x : ℂ_[p]) ^ n

def IsCrit (t : Bool) (χ : Ch L) : Prop := ∃ χ' k, IsLift B χ χ' k ∧ Crit B W t k

def Ch.conj {L₁ : LimitField p} (χ : Ch L) (a : 𝔾 p) (h : ∀ g ∈ L₁.toSubgroup, a * g * a⁻¹ ∈ L.toSubgroup) : Ch L₁ :=
  χ.comp ⟨((MulAut.conj a).toMonoidHom.comp L₁.toSubgroup.subtype).codRestrict _ fun x => h x x.2,
    ((IsTopologicalGroup.continuous_conj a).comp continuous_subtype_val).subtype_mk _⟩

def Ch.res {L₁ : LimitField p} (χ : Ch L) (h : L₁ ≤ L) : Ch L₁ := χ.comp ⟨Subgroup.inclusion h, continuous_inclusion h⟩

structure IsFix (ν : Ch L) : Prop where
  fin : IsOfFinOrder ν
  inertia : ∃ e : ℕ, ∀ (w : Place p) (g : L.toSubgroup), g.1 ∈ w.I → ν g ^ p ^ e = 1
  unr : ∃ S, IsLevel L.toSubgroup S ∧ Z.UnrOut S ν

variable (L) in
def cen : Ch L := Classical.epsilon fun ϰ => ∃ ω, IsLift B ϰ ω 0 ∧ ∀ᶠ m in NatHyperfilter, IsCC B (π m) (ω m)

variable (L) in
def Generic (f : ℕ) : Prop := ∀ v, Place.ofSeq p v ∈ pPlaces p → ∃ (d : ℕ) (α : Fin d → ℂ_[p]ˣ),
  (∀ᶠ m in NatHyperfilter, ((π m).H B.ι (v m)).natDegree = d) ∧
  (∀ i, Tendsto (fun m => ((π m).H B.ι (v m)).coeff i) NatHyperfilter (𝓝 ((∏ j, (1 - C (α j : ℂ_[p]) * X)).coeff i))) ∧
  (Pairwise fun i j => ∀ k : ℤ, (α i : ℂ_[p]) ^ f ≠ (α j : ℂ_[p]) ^ f * (p : ℂ_[p]) ^ k) ∧
  (d = W.N ∨ d + 1 = W.N ∧ ∃ g : L.toSubgroup, g.1 ∈ (Place.ofSeq p v).I ∧ cen B L π g ^ f ≠ 1)

variable {A A₁ : Type} [CommRing A] [IsLocalRing A] [CommRing A₁] [IsLocalRing A₁] {L₁ : LimitField p}

variable {B W π}

end ArtinSoluble.L.Fam
