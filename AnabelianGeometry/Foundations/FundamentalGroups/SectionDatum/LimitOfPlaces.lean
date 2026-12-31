import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Part05
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.OrbitSums
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.SectionDatumSenTheory
open PadicSections.G.HR
section D
variable {l : ℕ} [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (k : FinitePadicSubfield l)
def ClosedCommutatorSubgroup (l : ℕ) : Subgroup (MarkedLineGaloisGroup l a3) := (commutator (MarkedLineGaloisGroup l a3)).topologicalClosure
def LevelFixingSubgroup (ρ : PruferNode l 2 → MarkedLineTower l a3) (N : ℕ) : Set (MarkedLineGaloisGroup l a3) := {g | ∀ x, l ^ N • x = 0 → g (ρ x) = ρ x}
def IsUnramifiedCharacter₄ {A : Type} [AddCommGroup A] [TopologicalSpace A] (H : Set (MarkedLineGaloisGroup l a3)) (n : MarkedLineGaloisGroup l a3 → A) : Prop :=
  (∀ g ∈ H, ∀ h ∈ H, n (g * h) = n g + n h) ∧ ContinuousOn n H ∧ ∀ W : PuncturedLineTowerPlace l a3, ∀ g ∈ H, g ∈ twStab W → n g = 0
def Spl (s : Au l → TripodTowerAut l) (H : Set (MarkedLineGaloisGroup l a3)) (c : Au l → MarkedLineGaloisGroup l a3) : Prop := ∃ v : (MarkedLineGaloisGroup l a3 → ℂ_[l]) →ₗ[ℂ_[l]] ℂ_[l],
  ∀ σ, IsIsometryFixingField k σ → c σ ∈ H ∧ ∀ n n', IsUnramifiedCharacter₄ H n → IsUnramifiedCharacter₄ H n' →
    (∀ f ∈ H, ∀ f', twIsConj (s σ) f f' → n f' = σ (n' f)) → n (c σ) = σ (v n') - v n
def tw (c : MarkedLineGaloisGroup l a3) (π : TripodTowerAut l) : TripodTowerAut l := c.toRingEquiv * π
def Cyc (s : Au l → TripodTowerAut l) (H : Set (MarkedLineGaloisGroup l a3)) {N : ℕ} (n : Fin N → ℤ) (P : Fin N → Pc ι) (w : Au l → Equiv.Perm (Fin N))
    (g : Au l → Fin N → MarkedLineGaloisGroup l a3) : Prop := (HoldsOnOpenSubgroup₂ fun σ => w σ = 1) ∧ ∀ σ, IsIsometryFixingField k σ → (∀ τ, IsIsometryFixingField k τ → w (σ * τ) = w σ * w τ) ∧
  ∀ j, n (w σ j) = n j ∧ g σ j ∈ H ∧ Kq (P j) (P (w σ j)) (tw (g σ j) (s σ)) σ
def IsTowerLayer₄ (s : Au l → TripodTowerAut l) (H : Set (MarkedLineGaloisGroup l a3)) {L : Type} [Field L] [Algebra Qb L] (j : L →+* MarkedLineTower l a3)
    (sL : Au l → B.ConstantPreservingAut₃ Qb L) : Prop := (∀ c, j (algebraMap Qb L c) = cM l a3 c) ∧ (∀ z, z ∈ j.range ↔ ∀ g ∈ H, g z = z) ∧
  ∀ σ, IsIsometryFixingField k σ → ∀ z, j ((sL σ).σ z) = s σ (j z)
def IsSectionFixedPlace (s : Au l → TripodTowerAut l) (P : Pc ι) : Prop := HoldsOnOpenSubgroup₂ fun σ => ∃ c ∈ ClosedCommutatorSubgroup l, Kq P P (tw c (s σ)) σ
def HasRationalKummerClasses (ρ : PruferNode l 2 → MarkedLineTower l a3) (s : Au l → TripodTowerAut l) : Prop := ∃ (d : ℕ) (a : Fin 2 → ℂ_[l]) (γ : PruferNode l 2 → ℂ_[l]),
  ¬ l ∣ d ∧ (∀ j, a j ∈ k.1 ∧ a j ≠ 0) ∧ Rts a γ ∧ ∀ σ κ, IsIsometryFixingField k σ → IsKummerCharacter₄ e ρ (s σ) κ → ∀ x, σ (γ x) = E.1 (κ ![d • x 0, x 1]) * γ x
def DiffersBySplitClassAtAllLevels (ρ : PruferNode l 2 → MarkedLineTower l a3) (s : Au l → TripodTowerAut l) : Prop := ∀ N (k' : FinitePadicSubfield l) (c : Au l → MarkedLineGaloisGroup l a3), k.1 ≤ k'.1 →
  (∀ σ, IsIsometryFixingField k' σ → c σ ∈ LevelFixingSubgroup ρ N) → Sec ι k' (fun σ => tw (c σ) (s σ)) → IsPt ι k' (fun σ => tw (c σ) (s σ)) → Spl k' s (LevelFixingSubgroup ρ N) c
def IsPointOrCuspSectionFamily (s : Au l → TripodTowerAut l) {N : ℕ} (P : Fin N → Pc ι) (γ : Fin N → Au l → MarkedLineGaloisGroup l a3) : Prop :=
  (∀ r, Sec ι k (fun σ => tw (γ r σ) (s σ)) ∧ ∀ σ, IsIsometryFixingField k σ → γ r σ ∈ ClosedCommutatorSubgroup l ∧ Kq (P r) (P r) (tw (γ r σ) (s σ)) σ) ∧
  ∀ P', IsSectionFixedPlace ι s P' → ∃! r, ∃ f ∈ ClosedCommutatorSubgroup l, Kq (P r) P' f.toRingEquiv 1
def Mean (s : Au l → TripodTowerAut l) {N : ℕ} (γ : Fin N → Au l → MarkedLineGaloisGroup l a3) (c : Fin N → ℤ_[l]) : Prop := ∑ r, c r = 1 ∧
  ∃ f ∈ ClosedCommutatorSubgroup l, ∀ σ, IsIsometryFixingField k σ → ∀ f', twIsConj (s σ) f f' → ∀ n : MarkedLineGaloisGroup l a3 → ℂ_[l], IsUnramifiedCharacter₄ (ClosedCommutatorSubgroup l) n →
    ∑ r, zc (c r) * n (γ r σ) = n f - n f'
end D
def BlochKatoFermatCurves : Prop := ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (ι : Qb →+* ℂ_[l]) (ρ : PruferNode l 2 → MarkedLineTower l a3) (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l) (M : ℕ),
  Rts (q3 l) ρ → Sec ι k s → DiffersBySplitClassAtAllLevels ι k ρ s → 1 ≤ M →
  (IsPt ι k s → ∀ c, Spl k s (LevelFixingSubgroup ρ M) c → ∃ (N : ℕ) (n : Fin N → ℤ) (P : Fin N → Pc ι) (w : _) (g : _), Cyc ι k s (LevelFixingSubgroup ρ M) n P w g ∧
    ∑ j, n j = 0 ∧ ∀ σ, IsIsometryFixingField k σ → ∀ m : MarkedLineGaloisGroup l a3 → ZMod l, IsUnramifiedCharacter₄ (LevelFixingSubgroup ρ M) m → ∑ j, n j • m (g σ j) = m (c σ)) ∧
  ∀ (L : Type) [Field L] [Algebra Qb L] (j : L →+* MarkedLineTower l a3) sL, IsTowerLayer₄ k s (LevelFixingSubgroup ρ M) j sL →
    ∃ D : B.HDiv Qb L, ¬ (l : ℤ) ∣ B.HDiv.deg D ∧ ∀ σ, IsIsometryFixingField k σ → B.HDiv.push (sL σ) D - D ∈ B.Prin Qb L
def AA {l : ℕ} [Fact l.Prime] (ι : Qb →+* ℂ_[l]) (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l) : Prop :=
  ∀ (k' : FinitePadicSubfield l) (N : ℕ) (P : Fin N → Pc ι) (γ : _), k.1 ≤ k'.1 → IsPointOrCuspSectionFamily ι k' s P γ → ∃ c, Mean k' s γ c
def Lw : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Qb →+* ℂ_[l]) (C : Type) [NormedField C] (U : Ultrafilter ℕ) (lm : (ℕ → ℂ_[l]) → C)
    (P : ℕ → Pc ι), Big l C → IsUltralimit₂ U lm → ∃ (W : ValuationSubring (MarkedLineTower l a3)) (f : W →+* C), IsLocalHom f ∧ ∀ z,
  (z ∈ W ↔ ∃ K, ∀ᶠ i in U, ∃ h : z ∈ (P i).W, ‖(P i).f ⟨z, h⟩‖ ≤ K) ∧ ∀ (h : z ∈ W) x, IsBoundedPadicSequence x →
    (∀ᶠ i in U, ∃ h : z ∈ (P i).W, (P i).f ⟨z, h⟩ = x i) → f ⟨z, h⟩ = lm x
def A1 : Prop := BlochKatoFermatCurves → ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) →
  ∀ ρ : PruferNode l 2 → MarkedLineTower l a3, Rts (q3 l) ρ → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), Sec ι k s → l ≠ 2 → HasRationalKummerClasses E e k ρ s → DiffersBySplitClassAtAllLevels ι k ρ s → IsPt ι k s →
  ∀ (N : ℕ) (P : Fin N → Pc ι) γ c, IsPointOrCuspSectionFamily ι k s P γ → (∀ M, Spl k s (LevelFixingSubgroup ρ M) c) → ∀ M, ∃ n : Fin N → ZMod l, ∃ f ∈ ClosedCommutatorSubgroup l,
    ∀ σ, IsIsometryFixingField k σ → ∀ f', twIsConj (s σ) f f' → ∀ m : MarkedLineGaloisGroup l a3 → ZMod l, IsUnramifiedCharacter₄ (LevelFixingSubgroup ρ M) m →
      m (c σ) = ∑ r, n r * m (γ r σ) + m f' - m f
def Tq : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) →
  ∀ ρ : PruferNode l 2 → MarkedLineTower l a3, Rts (q3 l) ρ → ∀ c ∈ ClosedCommutatorSubgroup l, (∀ M (m : MarkedLineGaloisGroup l a3 → ZMod l), IsUnramifiedCharacter₄ (LevelFixingSubgroup ρ M) m → m c = 0) →
  ∃ c' ∈ ClosedCommutatorSubgroup l, c * (c' ^ l)⁻¹ ∈ Fpp l
def A2 : Prop := BlochKatoFermatCurves → ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (e : PruferGroup l → Qb) (ι : Qb →+* ℂ_[l]), (∀ y, ι (e y) = E.1 y) →
  ∀ ρ : PruferNode l 2 → MarkedLineTower l a3, Rts (q3 l) ρ → ∀ (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l), Sec ι k s → l ≠ 2 → HasRationalKummerClasses E e k ρ s → DiffersBySplitClassAtAllLevels ι k ρ s → AA ι k s
def Kb : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) (g : PruferNode l 1 → ℂ_[l]) (κ : Au l → PruferNode l 1 →+ PruferGroup l), HasGrowthOrder E 0 g →
  (∀ σ, IsIsometryFixingField k σ → ∀ x, E.1 (κ σ x) * σ (g x) = g x) → ∃ η : PruferNode l 1 →+ PruferGroup l, ∀ x, g x = g 0 * E.1 (η x)
end PadicSections.G.SectionDatumSenTheory
