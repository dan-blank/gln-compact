import GaussianModel.ArthurParameters.SquareIntegrable.Lamination.Defs
import GaussianModel.Ramanujan.Laminations.Product.Main
import GaussianModel.Ramanujan.Laminations.Operators.Resolutions
import GaussianModel.Ramanujan.Variety.Smooth.FlatOn
import GaussianModel.Ramanujan.Averaging.Main

namespace RamanujanBound.Variety

open CategoryTheory TensorProduct

variable {k : Type} [Field k] {X Y : Variety k}

namespace Mod

variable {f : Map Y X} {M : X.Mod}

theorem resolved_of_subsingleton {M : X.Mod} (h : Subsingleton M) : ∀ l, M.Resolved l
  | [] => trivial
  | _ :: l => ⟨Empty, 0, fun m => Subsingleton.elim 0 m ▸ zero_mem _, resolved_of_subsingleton inferInstance l⟩

theorem resolvable_const_twist (U : Type) [AddCommGroup U] [Module k U] (g : X.G) : ((X.const U).twist g).Resolvable
  | 0 => ⟨[], rfl, trivial⟩
  | n + 1 => by
    let b := (Module.Basis.ofVectorSpace k U).baseChange X.A
    refine ⟨-g :: .replicate n 0, by simp, _, ⟨b.repr.symm.toLinearMap, fun {h x} m => ?_⟩, Quotient.ind fun x => ?_, resolved_of_subsingleton ⟨fun x y => ?_⟩ _⟩
    · rw [Submodule.mem_iInf, neg_neg] at m
      rw [b.coe_repr_symm, Finsupp.linearCombination_apply]
      exact sum_mem fun i _ => by simpa [b, smul_tmul'] using tmul_mem_constDeg (X := X) (m i) i.1
    · exact Set.mem_of_eq_of_mem ((Submodule.Quotient.mk_eq_zero b.repr.symm.toLinearMap.range).2 (b.repr.symm.surjective x)) (zero_mem _)
    · exact Subtype.ext (b.repr.symm.injective (x.2.trans y.2.symm))

end Mod

namespace Covering

variable {Γ Ω : Type} [Group Γ] {C : X.Covering Γ} [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] {p : ℕ} {F : Fld p}

noncomputable def Lamination.toWeakLamination (L : C.Lamination 𝒞 F) : C.Laminates 𝒞 F := { L with
  N := (X.const L.U).twist L.deg
  flat := flatOn_of_flat (M := X.A ⊗[k] L.U)
  resolvable := Mod.resolvable_const_twist _ _
  e_mem B y n γ := (L.e_mem B y n γ).imp fun _ => .imp_right (.imp fun _ => .imp_left fun h => Mod.mem_of_eq (X.const L.U) h (by abel))
  symbols ι D o := (L.symbols ι D o).map fun S => ⟨S.toRandomOps, S.σ.liftBaseChange X.A,
    fun h => constDeg_induction h (fun _ a u => smul_mem_formal (M := X.const S.R) a (S.σ_mem u)) fun _ _ a b => by rw [map_add]; exact add_mem a b,
    fun γ (m : X.A ⊗[k] L.U) => by induction m <;> simp_all [S.σ_shift], S.σ_e⟩ }

end Covering

end RamanujanBound.Variety
