import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Defs
import Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.UnlinkedSupports
import Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.CongruenceEigenvectors
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)

namespace AutomorphyLifting
namespace IharaSystemOccurrence
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.HeckeEigensystems
noncomputable section
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {T : Finset (Ideal Zb)} {ι : Ql l ≃+* ℂ}
  {π' : Cusp K (Fin a)}

theorem out_nil (F : Fld) (P : Ideal Zb) : PolarisedDeformation.GreenbergWilesCohomology.Out F ∅ P := fun _ h => absurd h (Finset.notMem_empty _)

section eig
open _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.TameTaylorWilesSystems.IwahoriLevelPoints₂
variable {E : Cf l} {F L : Fld} [NumberField L]
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]
theorem exists_iwahori_hecke_eigenvalues (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1) (hBlk : ParahoricCharacters.IwahoriBlockCharacter) {τ : Γ → Matrix ι ι (OE E)}
    (𝒜 : AutomorphyLifting.LR.Aut D Δ E τ) {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ} {χ : ∀ w : Pl L, Fin a → Fv w → Ql l}
    (hQ : Adm F T Q b χ) {w : Pl L} (hwQ : w ∈ Q) (hb : ∀ i, b w i < a)
    (hχ1 : ∀ j y, Valued.v y = 1 → ‖χ w j y - 1‖ < 1) (hq : (Ideal.absNorm w.asIdeal : kl l) = 1)
    {ϖ : (Fv w)ˣ} (hϖ : Unif ϖ) (x : 𝒜.X) (hocc : 𝒜.OccursAtLevel Q b χ x) :
    ∃ f ∈ 𝒜.V x, f ≠ 0 ∧
      f ∈ Iso (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) fun i => χ w ⟨b w i, hb i⟩) ∧
      ∃ u : ℕ → Ql l, ∀ j ≤ a, u j ≠ 0 ∧
        hkR (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) fun i => χ w ⟨b w i, hb i⟩)
          (diagonalPowerOnSet ϖ (firstS a j)) f = u j • f := by
  obtain ⟨hgd, hmono, -, hχ⟩ := hQ.1 w hwQ
  set b' := Function.update b w fun i : Fin a => i.val with hb'
  set χ' := Function.update χ w fun i : Fin a => χ w ⟨b w i, hb i⟩ with hχ'
  have hbw : b' w = fun i => i.val := Function.update_self _ _ _
  have hχw : χ' w = fun i : Fin a => χ w ⟨b w i, hb i⟩ := Function.update_self _ _ _
  have hQ' : Adm F T Q b' χ' := ⟨fun w' hw' => by
      by_cases e : w' = w
      · subst e
        rw [hbw, hχw]
        exact ⟨hgd, fun i j h => h, fun i => i.2, fun _ => hχ _⟩
      · rw [show b' w' = b w' from Function.update_of_ne e _ _,
          show χ' w' = χ w' from Function.update_of_ne e _ _]
        exact hQ.1 w' hw', hQ.2⟩
  have hle := S_le_Iw' D (Δ := Δ) (τ := fun g => (τ g).map ((↑) : OE E → Ql l)) hBlk hwQ hb hmono hχ
  have hocc' : 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map ((↑) : OE E → Ql l)) Q b' χ' ≠ ⊥ := by
    obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).1 hocc
    exact (Submodule.ne_bot_iff _).2 ⟨f, ⟨hf.1, hle hf.2⟩, hf0⟩
  obtain ⟨f, hf, hf0, u, hu⟩ := AutomorphyLifting.LR.CongruenceEigenvectors.exists_iwahori_hecke_eigenvector D hFm hH1 𝒜 hQ' hwQ hbw
    (fun j y hy => by rw [hχw]; exact hχ1 _ y hy) hq hϖ x hocc'
  rw [hχw] at hu
  have h1τ : ((τ 1).map ((↑) : OE E → Ql l)) = 1 := by simp [𝒜.rep.1]
  have hinvτ : ∀ w, Gd F T w → ∀ g h, (τ (g * D.i w h)).map ((↑) : OE E → Ql l) = (τ g).map (↑) :=
    fun w hw g h => by simp only [𝒜.inv w hw g h]
  have hfI := S_le_Iso_at D h1τ hinvτ hQ' hwQ hf.2
  rw [hbw, hχw] at hfI
  exact ⟨f, hf.1, hf0, hfI, u, hu⟩
end eig

end
end IharaSystemOccurrence
end AutomorphyLifting
