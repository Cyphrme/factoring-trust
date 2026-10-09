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
  ("corollaries-engage", .given),  -- bl
  ("cor-eon", .mechanized),  -- bm
  ("cor-eon", .mechanized),  -- bn
  ("cor-eon", .anonymous),  -- bo
  ("cor-ealm", .mechanized),  -- bp
  ("cor-calm-cap", .mechanized),  -- bq
  ("cor-calm-cap", .reasoned),  -- br
  ("cor-calm-cap", .anonymous),  -- bs
  ("cor-restriction", .mechanized),  -- bt
  ("cor-break", .mechanized),  -- bu
  ("cor-eusynopsis-not-axis", .mechanized),  -- bv
  ("cor-eusynopsis-not-axis", .reasoned),  -- bw
  ("cor-forced-minimal", .reasoned),  -- bx
  ("cor-laws-proved", .mechanized),  -- by
  ("cor-lifting", .mechanized),  -- bz
  ("instances-engage", .given),  -- ca
  ("inst-class-named", .anonymous),  -- cb
  ("inst-class-named", .mechanized),  -- cc
  ("inst-class", .given),  -- cd
  ("inst-class", .mechanized),  -- ce
  ("inst-class", .anonymous),  -- cf
  ("inst-class", .anonymous),  -- cg
  ("inst-axes", .mechanized),  -- ch
  ("inst-constructed", .mechanized),  -- ci
  ("inst-bound", .reasoned),  -- cj
  ("inst-bound", .mechanized),  -- ck
  ("inst-bound", .anonymous),  -- cl
  ("inst-consistency", .anonymous),  -- cm
  ("inst-scale", .anonymous),  -- cn
  ("inst-currency", .reasoned),  -- co
  ("inst-currency", .mechanized),  -- cp
  ("inst-currency", .anonymous),  -- cq
  ("inst-why-eusynoptic-proofs", .reasoned),  -- cr
  ("inst-ads-line", .anonymous),  -- cs
  ("inst-practical-natural", .anonymous),  -- ct
  ("inst-identity", .mechanized),  -- cu
  ("inst-identity", .anonymous),  -- cv
  ("inst-identity-residue", .reasoned),  -- cw
  ("inst-identity-joint", .mechanized),  -- cx
  ("inst-surety", .mechanized),  -- cy
  ("inst-ceiling-nesting", .mechanized),  -- cz
  ("inst-ceiling-objective", .reasoned),  -- da
  ("self-instance-guard", .given),  -- db
  ("self-instance-classify", .reasoned),  -- dc
  ("self-instance-basis", .mechanized),  -- dd
  ("self-instance-classify", .reasoned),  -- de
  ("related-work-engage", .given),  -- df
  ("rw-question-not-posed", .anonymous),  -- dg
  ("rw-by-coordinate", .anonymous),  -- dh
  ("rw-concession", .anonymous),  -- di
  ("rw-concession", .reasoned),  -- dj
  ("rw-trust-literatures", .anonymous),  -- dk
  ("rw-near-compositions", .anonymous),  -- dl
  ("rw-near-compositions", .mechanized),  -- dm
  ("rw-lifting", .anonymous),  -- dn
  ("rw-lifting", .mechanized),  -- do
  ("field-engage", .given),  -- dp
  ("field-table", .anonymous),  -- dq
  ("field-nix", .anonymous),  -- dr
  ("field-nix", .reasoned),  -- ds
  ("field-table", .anonymous),  -- dt
  ("field-table", .reasoned),  -- du
  ("scope-guard", .mechanized),  -- dv
  ("scope-guard", .reasoned),  -- dw
  ("scope-guard", .anonymous),  -- dx
  ("scope-engage", .given),  -- dy
  ("scope-guard", .anonymous),  -- dz
  ("scope-guard", .reasoned),  -- ea
  ("scope-guard", .reasoned),  -- eb
  ("scope-guard", .given),  -- ec
  ("scope-one-message", .anonymous),  -- ed
  ("scope-no-prover", .reasoned),  -- ee
  ("scope-polynomial-stratum", .reasoned),  -- ef
  ("scope-polynomial-stratum", .mechanized),  -- eg
  ("scope-binding", .mechanized),  -- eh
  ("scope-representation-reading", .mechanized),  -- ei
  ("scope-classifies-nothing", .anonymous),  -- ej
  ("scope-commitment-source", .reasoned),  -- ek
  ("scope-commitment-source", .mechanized),  -- el
  ("scope-commitment-source", .reasoned),  -- em
  ("scope-commitment-source", .anonymous),  -- en
  ("scope-one-vouch", .mechanized),  -- eo
  ("scope-out", .given),  -- ep
  ("future-work-engage", .given),  -- eq
  ("fw-tree-records", .reasoned),  -- er
  ("fw-tree-records", .given),  -- es
  ("fw-crypto", .mechanized),  -- et
  ("fw-crypto", .given),  -- eu
  ("fw-crypto", .anonymous),  -- ev
  ("fw-distsys", .reasoned),  -- ew
  ("fw-distsys", .given),  -- ex
  ("fw-distsys", .anonymous),  -- ey
  ("fw-db-kr", .anonymous),  -- ez
  ("fw-epistemic", .anonymous),  -- fa
  ("fw-lifting", .mechanized),  -- fb
  ("fw-lifting", .given),  -- fc
  ("fw-growth-model", .anonymous),  -- fd
  ("fw-security", .given),  -- fe
  ("fw-engine", .anonymous),  -- ff
  ("fw-law", .anonymous),  -- fg
  ("fw-companions", .given),  -- fh
  ("conclusion-engage", .mechanized),  -- fi
  ("conclusion-engage", .given),  -- fj
  ("concl-the-line-closed", .given),  -- fk
  ("ack-write", .given),  -- fl
  ("ack-write", .anonymous)  -- fm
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
