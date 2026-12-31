import AutomorphicForms.GeneralLinear.NumberFields.Assembly.Frames.RationalFrame
import AutomorphicForms.GeneralLinear.Assembly.Statement.Towers
import GaussianModel.FormsAsCovers.Correspondence.Irreducible
import GaussianModel.FormsAsCovers.Correspondence.WeilSubgroupLabels
import GaussianModel.FormsAsCovers.Correspondence.Main

open NumberField Filter RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Link
open LanglandsGroupStatements

variable {n : ℕ} {E : Type} [Field E] [NumberField E]

theorem isCuspK_iff {φ : G E n → ℂ} : IsCuspK φ ↔ RamanujanBound.Statement.IsCuspForm φ := by
  have e : IsCuspidalK φ ↔ RamanujanBound.Statement.IsCuspidal φ := by
    simp only [IsCuspidalK, RamanujanBound.Statement.IsCuspidal, Main.SatakeParameterComparison.unipotent_eq]
  exact ⟨fun h => ⟨h.ne, h.cont, h.bdd, h.inv, e.1 h.cusp⟩, fun h => ⟨h.ne_zero, h.continuous, h.bounded, h.left, e.2 h.cuspidal⟩⟩

theorem hasSatakeK_iff {v : Pl E} {φ : G E n → ℂ} {α : Fin n → ℂ} : HasSatakeK v φ α ↔ RamanujanBound.Statement.HasSatake v φ α := by
  have e (ϖ : (v.adicCompletion E)ˣ) (j : ℕ) : (RamanujanBound.Statement.heckeMatrix ϖ j : GL (Fin n) _) = blockScalarDiagonal j ϖ := by
    refine Units.ext (congrArg diagonal (funext fun a => ?_))
    exact apply_ite Units.val _ _ _
  refine ⟨fun h => ⟨h.unr, fun ϖ hϖ j h1 hj g => ?_⟩, fun h => ⟨h.unramified, fun ϖ hϖ j h1 hj g => ?_⟩⟩
  · rw [e]; exact h.eig ϖ hϖ j h1 hj g
  · have := h.hecke ϖ hϖ j h1 hj g
    rw [e] at this; exact this

def toReleaseK (f : EigenformK n E) : FormsOfAllRanks.Statement.Eigenform n E :=
  ⟨f.φ, f.S, f.α, isCuspK_iff.1 f.cusp, fun v hv => hasSatakeK_iff.1 (f.sat v hv)⟩

def ofReleaseK (f : FormsOfAllRanks.Statement.Eigenform n E) : EigenformK n E :=
  ⟨f.φ, f.S, f.α, isCuspK_iff.2 f.cusp, fun v hv => hasSatakeK_iff.2 (f.satake v hv)⟩

theorem baseChange (h : FormsAsCovers.Statement.BaseChange E) : BaseChange E := fun n hn f => by
  obtain ⟨l, hl⟩ := h n hn (toRelease f)
  refine ⟨l.map fun x => ⟨x.1, ofReleaseK x.2⟩, fun p hp v j e => ⟨fun g hg => ?_, ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hg
    exact (hl p hp v j e).1 x hx
  · rw [Multiset.bind_map]
    exact (hl p hp v j e).2

def toUnitaryRep {Z : GaussianFoundations.Flow} {d : ℕ} (σ : Param Z.carrier d) (h : ∀ t, σ (Z.real t) = 1) : GaussianFoundations.Zeros.URep Z where
  ι := Fin d
  hom := (unitaryGroup (Fin d) ℂ).subtype.comp σ.toMonoidHom
  continuous := continuous_subtype_val.comp σ.continuous
  unitary z := congrArg Subtype.val (map_inv σ z)
  real t := congrArg Subtype.val (h t)

variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z}

def level (hA : LanglandsGroupTheory.IsAbsolute N) (Λ : LanglandsGroupTheory.Labels N E) : Level E (LanglandsGroupTheory.Represents Θ) where
  H := Λ.group
  real := (FormsAsCovers.Close.flow Λ).real
  real_comm := (FormsAsCovers.Close.flow Λ).real_comm
  IsFrob := Λ.IsFrob
  ex := Λ.eventually_exists
  absolute _ h := (h.absolute hA).2 Λ
  param d ρ := by
    obtain ⟨α, h, e⟩ := FormsAsCovers.Close.exists_represents Λ (χ := fun g => (ρ g).val.trace) (Automorphic.isChar_iff.2 ⟨ρ.toMonoidHom, ρ.continuous, fun _ => rfl⟩)
    exact ⟨α, h, e.mono fun v e u hu => by simpa [LanglandsGroupTheory.Forms.powerSum] using e u hu 1⟩
  Fr := (FormsAsCovers.Close.exists_frobenius Λ).choose
  frob := (FormsAsCovers.Close.exists_frobenius Λ).choose_spec.large
  cheb d σ hσ hr h1 u hu hc :=
    (FormsAsCovers.Close.exists_frobenius Λ).choose_spec.tendsto_re (χ := fun g => (σ g).val.trace)
      ⟨toUnitaryRep (Z := FormsAsCovers.Close.flow Λ) σ hr, ⟨⟨⟨0, hσ.1⟩⟩, hσ.2⟩, rfl⟩ h1 hu hc

end GeneralLinearForms.Link
