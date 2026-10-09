-- GENERATED — DO NOT EDIT.
--   Regenerate with: python3 docs/paper/tools/make_appendices.py
--   Source: the claim markers in every section file index.qmd includes.
import Evidence.Grades

/-!
# Evidence.SelfInstance — the paper, graded by its own model

Generated from the paper's claim markers: one entry per claim of the
reviewer's guide, in its order, with the claim's obligation id and
grade. The two theorems check by kernel evaluation that every claim's
grade is `Evidence.classify`'s verdict on it, under the
instantiation of `Evidence.Grades`: once admitting only the build as
corroborator, once admitting the reader's re-run of an argument too.
-/

namespace Evidence.SelfInstance

open Evidence.Grades

/-- The paper's claims in the guide's order: obligation id and grade. -/
def claims : List (String × Grade) := [
  ("abstract-engage", .given),  -- a
  ("abs-line", .anonymous),  -- b
  ("abs-grants", .given),  -- c
  ("abs-jointly-necessary", .mechanized),  -- d
  ("abs-arity", .reasoned),  -- e
  ("abs-grammar", .anonymous),  -- f
  ("gram-composition", .mechanized),  -- g
  ("gram-interval", .mechanized),  -- h
  ("gram-two-calculi", .mechanized),  -- i
  ("abs-demonstration", .mechanized),  -- j
  ("abs-liveness-retro", .anonymous),  -- k
  ("abs-break", .mechanized),  -- l
  ("abs-axioms", .mechanized),  -- m
  ("abs-guard", .given),  -- n
  ("intro-engage", .given),  -- o
  ("intro-setting", .given),  -- p
  ("intro-grants", .given),  -- q
  ("intro-thesis", .mechanized),  -- r
  ("intro-axes", .given),  -- s
  ("intro-provenance-frame", .given),  -- t
  ("intro-cells", .mechanized),  -- u
  ("intro-purpose", .given),  -- v
  ("intro-theorem-named", .mechanized),  -- w
  ("intro-instances-named", .mechanized),  -- x
  ("intro-the-line", .anonymous),  -- y
  ("intro-industry", .anonymous),  -- z
  ("intro-discipline-stated", .given),  -- aa
  ("intro-lifting", .anonymous),  -- ab
  ("intro-contributions", .anonymous),  -- ac
  ("intro-lifting", .mechanized),  -- ad
  ("intro-engine-status", .anonymous),  -- ae
  ("intro-contributions", .anonymous),  -- af
  ("intro-contributions", .anonymous),  -- ag
  ("asm-grants", .given),  -- ah
  ("asm-grant-one", .mechanized),  -- ai
  ("asm-deployed", .vouched),  -- aj
  ("asm-grant-two", .reasoned),  -- ak
  ("asm-count", .mechanized),  -- al
  ("asm-adversary", .given),  -- am
  ("asm-bounds", .given),  -- an
  ("model-engage", .given),  -- ao
  ("model-thread", .mechanized),  -- ap
  ("model-forced", .mechanized),  -- aq
  ("model-free", .reasoned),  -- ar
  ("char-engage", .given),  -- as
  ("char-legs", .mechanized),  -- at
  ("char-cap", .mechanized),  -- au
  ("char-write-once", .mechanized),  -- av
  ("char-main", .mechanized),  -- aw
  ("asm-pullback", .mechanized),  -- ax
  ("asm-pullback-reading", .reasoned),  -- ay
  ("char-limits", .mechanized),  -- az
  ("asm-priced", .reasoned),  -- ba
  ("char-noncrossing", .mechanized),  -- bb
  ("char-representation", .mechanized),  -- bc
  ("char-owners", .mechanized),  -- bd
  ("char-uniqueness", .mechanized),  -- be
  ("char-rank", .mechanized),  -- bf
  ("char-cube", .mechanized),  -- bg
  ("char-complete", .mechanized),  -- bh
  ("char-three", .reasoned),  -- bi
  ("char-error", .reasoned),  -- bj
  ("char-prior", .vouched),  -- bk
  ("rep-engage", .mechanized),  -- bl
  ("rep-faces", .mechanized),  -- bm
  ("rep-eon", .vouched),  -- bn
  ("rep-repair", .mechanized),  -- bo
  ("rep-representation", .mechanized),  -- bp
  ("rep-asymmetry", .mechanized),  -- bq
  ("rep-open", .mechanized),  -- br
  ("instances-engage", .given),  -- bs
  ("inst-class-named", .anonymous),  -- bt
  ("inst-class-named", .mechanized),  -- bu
  ("inst-class", .given),  -- bv
  ("inst-class", .mechanized),  -- bw
  ("inst-class", .anonymous),  -- bx
  ("inst-class", .anonymous),  -- by
  ("inst-axes", .mechanized),  -- bz
  ("inst-constructed", .mechanized),  -- ca
  ("inst-bound", .reasoned),  -- cb
  ("inst-bound", .mechanized),  -- cc
  ("inst-bound", .anonymous),  -- cd
  ("inst-consistency", .anonymous),  -- ce
  ("inst-scale", .anonymous),  -- cf
  ("inst-currency", .reasoned),  -- cg
  ("inst-currency", .mechanized),  -- ch
  ("inst-currency", .anonymous),  -- ci
  ("inst-why-eusynoptic-proofs", .reasoned),  -- cj
  ("inst-ads-line", .anonymous),  -- ck
  ("inst-practical-natural", .anonymous),  -- cl
  ("inst-identity", .mechanized),  -- cm
  ("inst-identity", .anonymous),  -- cn
  ("inst-identity-residue", .reasoned),  -- co
  ("inst-identity-joint", .mechanized),  -- cp
  ("inst-surety", .mechanized),  -- cq
  ("inst-ceiling-nesting", .mechanized),  -- cr
  ("inst-ceiling-objective", .reasoned),  -- cs
  ("self-instance-guard", .given),  -- ct
  ("self-instance-classify", .reasoned),  -- cu
  ("self-instance-basis", .mechanized),  -- cv
  ("self-instance-classify", .reasoned),  -- cw
  ("related-work-engage", .given),  -- cx
  ("rw-question-not-posed", .anonymous),  -- cy
  ("rw-by-coordinate", .anonymous),  -- cz
  ("rw-concession", .anonymous),  -- da
  ("rw-concession", .reasoned),  -- db
  ("rw-trust-literatures", .anonymous),  -- dc
  ("rw-near-compositions", .anonymous),  -- dd
  ("rw-near-compositions", .mechanized),  -- de
  ("rw-lifting", .anonymous),  -- df
  ("rw-lifting", .mechanized),  -- dg
  ("field-engage", .given),  -- dh
  ("field-table", .anonymous),  -- di
  ("field-nix", .anonymous),  -- dj
  ("field-nix", .reasoned),  -- dk
  ("field-table", .anonymous),  -- dl
  ("field-table", .reasoned),  -- dm
  ("scope-guard", .mechanized),  -- dn
  ("scope-guard", .reasoned),  -- do
  ("scope-guard", .anonymous),  -- dp
  ("scope-engage", .given),  -- dq
  ("scope-guard", .anonymous),  -- dr
  ("scope-guard", .reasoned),  -- ds
  ("scope-guard", .reasoned),  -- dt
  ("scope-guard", .given),  -- du
  ("scope-one-message", .anonymous),  -- dv
  ("scope-no-prover", .reasoned),  -- dw
  ("scope-polynomial-stratum", .reasoned),  -- dx
  ("scope-polynomial-stratum", .mechanized),  -- dy
  ("scope-binding", .mechanized),  -- dz
  ("scope-representation-reading", .mechanized),  -- ea
  ("scope-classifies-nothing", .anonymous),  -- eb
  ("scope-commitment-source", .reasoned),  -- ec
  ("scope-commitment-source", .mechanized),  -- ed
  ("scope-commitment-source", .reasoned),  -- ee
  ("scope-commitment-source", .anonymous),  -- ef
  ("scope-one-vouch", .mechanized),  -- eg
  ("scope-out", .given),  -- eh
  ("future-work-engage", .given),  -- ei
  ("fw-tree-records", .reasoned),  -- ej
  ("fw-tree-records", .given),  -- ek
  ("fw-crypto", .mechanized),  -- el
  ("fw-crypto", .given),  -- em
  ("fw-crypto", .anonymous),  -- en
  ("fw-distsys", .reasoned),  -- eo
  ("fw-distsys", .given),  -- ep
  ("fw-distsys", .anonymous),  -- eq
  ("fw-db-kr", .anonymous),  -- er
  ("fw-epistemic", .anonymous),  -- es
  ("fw-lifting", .mechanized),  -- et
  ("fw-lifting", .given),  -- eu
  ("fw-growth-model", .anonymous),  -- ev
  ("fw-security", .given),  -- ew
  ("fw-engine", .anonymous),  -- ex
  ("fw-law", .anonymous),  -- ey
  ("fw-companions", .given),  -- ez
  ("conclusion-engage", .mechanized),  -- fa
  ("conclusion-engage", .given),  -- fb
  ("concl-the-line-closed", .given),  -- fc
  ("ack-write", .given),  -- fd
  ("ack-write", .anonymous)  -- fe
]

/-- **The grades are the classifier's verdicts, admitting only the
    build.** Given claims are given, anonymous ones
    unestablished, vouched and reasoned ones vouched, mechanized ones
    closed. -/
theorem grades_machineOnly :
    verdicts machineOnly claims = claims.map (fun c => c.2.bucket false) := by
  decide +kernel

/-- **The grades are the classifier's verdicts, admitting the reader's
    re-run.** As `grades_machineOnly`, except that reasoned claims
    are closed. -/
theorem grades_readerAdmitting :
    verdicts readerAdmitting claims = claims.map (fun c => c.2.bucket true) := by
  decide +kernel

end Evidence.SelfInstance
