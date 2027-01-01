import ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms
noncomputable section
namespace ArtinSoluble.L.Rep.Ind
open Matrix C.Gal Module IsLocalRing
variable {A R R' Γ ι : Type} [CommRing A] [CommRing R] [CommRing R'] [Algebra A R] [Fintype ι] [DecidableEq ι]

theorem val_map (f : R →+* R') (c : Γ →₀ R) (z : Γ → R) : val (c.mapRange f f.map_zero) (fun g => f (z g)) = f (val c z) := by
  simp [val, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, map_finsuppSum]

def KillsCoboundaries (χ : Γ → R) (c : Γ →₀ R) : Prop := val c (χ · - 1) = 0

theorem KillsCoboundaries.map {χ : Γ → R} {c} (h : KillsCoboundaries χ c) (f : R →+* R') {χ'} (e : ∀ g, f (χ g) = χ' g) : KillsCoboundaries χ' (c.mapRange f f.map_zero) := by
  have := (val_map f c _).trans (congrArg f h)
  simpa only [KillsCoboundaries, map_sub, map_one, e, map_zero] using this

variable [Group Γ] [TopologicalSpace Γ]

variable (A) in
def Coc (χ z : Γ → R) : Prop := (∀ g h, z (g * h) = z g + χ g * z h) ∧ IsCont A z

variable {ρ : MatRep Γ Unit R}

theorem mem_cocycleFam_empty_iff {h} : h ∈ ρ.cocycleFam A ∅ R ↔ Coc A (ρ · () ()) (h · ()) :=
  ⟨fun (a : IsContCocycle ..) => ⟨fun g x => by simp [a.mul, mulVec, dotProduct], a.cont.apply ()⟩,
    fun a => ⟨fun g x => funext fun _ => by simpa [mulVec, dotProduct] using a.1 g x, .pi fun _ => a.2, nofun⟩⟩

variable (A) in
structure Free (χ : Γ → R) (c : ι → Γ →₀ R) : Prop where
  cl : ∀ i, KillsCoboundaries χ (c i)
  dual : ∀ j, ∃ z, Coc A χ z ∧ ∀ i, val (c i) z = if i = j then 1 else 0

variable [CA.IsCNL A] {d : (Option ι → Γ) → R} {c e : ι → Γ →₀ R} {g : Γ}

end ArtinSoluble.L.Rep.Ind
