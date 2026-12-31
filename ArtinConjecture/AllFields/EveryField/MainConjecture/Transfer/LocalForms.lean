import ArtinConjecture.AllFields.EveryField.MainConjecture.Transfer.Support
import ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import ArtinConjecture.AllFields.EveryField.MainConjecture.XiElement
import ArtinConjecture.AllFields.EveryField.MainConjecture.PositionPart01
import ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
noncomputable section
namespace ArtinAllFields.EF.MC.Tr
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries Gal
variable {p : ℕ} [Fact p.Prime] {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {t : Bool}
  {k : PField p} [FiniteDimensional ℚ_[p] k] [HasQuad k]

section
variable {Λ Λ' A A' : Type} [CommRing Λ] [IsCNL Λ] [CommRing Λ'] [IsCNL Λ'] [CommRing A] [IsCNL A] [CommRing A'] [IsCNL A']
  {j : Blk.Unr p →+* Λ} {f : Λ →+* A} {f' : Λ' →+* A'} {r : MatRep k.fixingSubgroup ι Λ} {c c' : σ → Form k.fixingSubgroup ι A} {M M' : Matrix σ σ A}

variable (f r c c' M) in
def Passes : Prop := ∀ i, (c' i).on f r = ∑ l, M i l • (c l).on f r

theorem exists_passes (h : FromEdge j f r) (hp : p ≠ 2) (a : IsPos t j f r c) (b : IsPos t j f r c') : ∃ M, Passes f r c c' M :=
  Classical.axiom_of_choice fun i => (h.isForm_iff hp a).1 (b.form i)

theorem Passes.mul (P : Passes f r c c' M) (z : σ → _) : (Matrix.of fun i l => (c' i).on f r (z l)) = M * Matrix.of fun i l => (c i).on f r (z l) := by
  ext i l; simp [P i, Matrix.mul_apply]

theorem Passes.map (P : Passes f r c c' M) (h : FromEdge j f r) (hp : p ≠ 2) (a : IsPos t j f r c) (b : IsPos t j f r c') (φ : Λ →+* Λ') [IsLocalHom φ]
    (α : A →+* A') [IsLocalHom α] (e : α.comp f = f'.comp φ) : Passes f' (r.map φ) (fun i => (c i).map α) (fun i => (c' i).map α) (α.mapMatrix M) := by
  obtain ⟨M', Q⟩ := exists_passes (h.map φ α e) hp (a.mapLocal φ α e) (b.mapLocal φ α e)
  have ex (z : contCocycles Λ r.lin ∅) : ∃ y, ∀ c : Form _ ι A, (c.map α).on f' (r.map φ) y = α (c.on f r z) := by
    refine ⟨⟨fun g i => φ (z.1 g i), fun g g' => funext fun i => ?_, .pi fun i => (z.2.cont.map (LinearMap.proj (R := Λ) i)).localHom φ, by simp⟩, fun c => ?_⟩
    · rw [z.2.mul]; exact (φ.map_add _ _).trans (congrArg _ (φ.map_mulVec (r g) (z.1 g') i))
    · have e (x) : α (f x) = f' (φ x) := RingHom.congr_fun e x
      simp [Form.on, Form.val, Form.map, Finsupp.sum_mapRange_index, map_finsuppSum, e]
  choose y hy using ex
  obtain ⟨z, u⟩ := a.indep
  have q := Q.mul fun l => y (z l)
  simp only [hy] at q
  rwa [(((Matrix.isUnit_iff_isUnit_det _).2 u).map α.mapMatrix).mul_right_cancel (a := α.mapMatrix M) (c := M') (by rw [← map_mul, ← P.mul]; exact q)]
end

variable {R G H : Type} [CommRing R] [IsCNL R] [PComplete p R] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] {N : Subgroup G}

instance isCNL_integralIwasawaAlgebra : IsCNL (𝕀 R G) := {}

def ps (A : Type) [CommRing A] (φ : G →ₜ* H) : Iwasawa A G →+* Iwasawa A H := (push A φ).toRingHom
instance {A : Type} [CommRing A] [PComplete p A] (φ : G →ₜ* H) : IsLocalHom (ps A φ) := ⟨(isLocalHom_push φ).1⟩

theorem universalTwist_apply_eq_of_mul_onePow {Γ : Type} [Group Γ] (ε : Γ →* ℤ_[p]ˣ) (π : Γ →* G) (x : MatRep Γ ι R) (g i l) :
    universalTwist ε π x g i l = Iwasawa.of _ (π g) * algebraMap R⟦X⟧ (𝕀 R G) (onePow R (unitLog₂ (ε g)) * algebraMap R _ (x g i l)) := rfl

variable {E : ImagQuad p} {B : Base p} {K : Fld E} [B.Over K.G] {j : Blk.Unr p →+* R} {x : MatRep K.G ι R} {T : K.Lev}

end ArtinAllFields.EF.MC.Tr
