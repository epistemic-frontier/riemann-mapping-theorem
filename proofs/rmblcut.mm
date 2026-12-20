
${
  rmcs348.1 $e |- ( ph -> A e. RR ) $.
  rmcs348.2 $e |- ( ph -> B e. RR ) $.
  rmcs348.3 $e |- ( ( A e. RR /\ ( A + B ) e. RR ) -> ps ) $.
  $( Shared derivation using syl2anc, readdcld. $)
  rmcs348 $p |- ( ph -> ps ) $=
    wph cA cr wcel cA cB caddc co cr wcel wps rmcs348.1 wph cA cB rmcs348.1
      rmcs348.2 readdcld rmcs348.3 syl2anc $.
$}

${
  rmws056.1 $e |- ( ph -> A e. RR+ ) $.
  rmws056.2 $e |- B e. RR+ $.
  $( Shared derivation using rpdivcld, a1i. $)
  rmws056 $p |- ( ph -> ( A / B ) e. RR+ ) $=
    wph cA cB rmws056.1 cB crp wcel wph rmws056.2 a1i rpdivcld $.
$}
${
  rmrg373.1 $e |- ( ph -> B e. RR ) $.
  rmrg373.2 $e |- ( ph -> C e. RR ) $.
  $( Shared derivation using rmcs348, elicc2. $)
  rmrg373 $p |- ( ph -> ( A e. ( B [,] ( B + C ) ) <-> ( A e. RR /\ B <_ A /\
    A <_ ( B + C ) ) ) ) $=
    wph cA cB cB cC caddc co cicc co wcel cA cr wcel cB cA cle wbr cA cB cC
      caddc co cle wbr w3a wb cB cC rmrg373.1 rmrg373.2 cB cB cC caddc co cA
      elicc2 rmcs348 $.
$}

${
  rmblmid.1 $e |- ( ph -> X e. RR ) $.
  rmblmid.2 $e |- ( ph -> R e. RR+ ) $.
  $( The second half of an edge ends at its original endpoint. $)
  rmblend $p |- ( ph -> ( ( X + ( R / 2 ) ) + ( R / 2 ) ) = ( X + R ) ) $=
    wph cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co cX cR c2 cdiv co cR
      c2 cdiv co caddc co caddc co cX cR caddc co wph cX cR c2 cdiv co cR c2
      cdiv co wph cX rmblmid.1 recnd wph cR c2 cdiv co wph cR c2 rmblmid.2 2rp
      rmws056 rpcnd wph cR c2 cdiv co wph cR c2 rmblmid.2 2rp rmws056 rpcnd
      addassd wph cR c2 cdiv co cR c2 cdiv co caddc co cR cX caddc wph cR wph
      cR rmblmid.2 rpcnd 2halvesd oveq2d eqtrd $.
  $( The coordinate of the midpoint is real. $)
  rmblmid $p |- ( ph -> ( X + ( R / 2 ) ) e. RR ) $=
    wph cX cR c2 cdiv co rmblmid.1 wph cR c2 rmblmid.2 2rp rmws056 rmut039 $.
  $( The midpoint belongs to the full closed interval. $)
  rmblmidin $p |- ( ph -> ( X + ( R / 2 ) ) e. ( X [,] ( X + R ) ) ) $=
    wph cX cR c2 cdiv co caddc co cX cX cR caddc co cicc co wcel cX cR c2 cdiv
      co caddc co cr wcel cX cX cR c2 cdiv co caddc co cle wbr cX cR c2 cdiv
      co caddc co cX cR caddc co cle wbr w3a wph cX cR c2 cdiv co caddc co cr
      wcel cX cX cR c2 cdiv co caddc co cle wbr cX cR c2 cdiv co caddc co cX
      cR caddc co cle wbr wph cX cR c2 cdiv co rmblmid.1 wph cR c2 rmblmid.2
      2rp rmws056 rmut039 wph cc0 cR c2 cdiv co cle wbr cX cX cR c2 cdiv co
      caddc co cle wbr wph cR c2 cdiv co wph cR c2 rmblmid.2 2rp rmws056
      rpge0d wph cX cR c2 cdiv co rmblmid.1 wph cR c2 cdiv co wph cR c2
      rmblmid.2 2rp rmws056 rpred addge01d mpbid wph cX cR c2 cdiv co caddc co
      cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co cX cR caddc co cle wph
      cc0 cR c2 cdiv co cle wbr cX cR c2 cdiv co caddc co cX cR c2 cdiv co
      caddc co cR c2 cdiv co caddc co cle wbr wph cR c2 cdiv co wph cR c2
      rmblmid.2 2rp rmws056 rpge0d wph cX cR c2 cdiv co caddc co cR c2 cdiv co
      wph cX cR c2 cdiv co rmblmid.1 wph cR c2 rmblmid.2 2rp rmws056 rmut039
      wph cR c2 cdiv co wph cR c2 rmblmid.2 2rp rmws056 rpred addge01d mpbid
      wph cR cX rmblmid.1 rmblmid.2 rmblend breqtrd 3jca wph cX cR c2 cdiv co
      caddc co cX cR rmblmid.1 wph cR rmblmid.2 rpred rmrg373 mpbird $.
$}

${
  $d t X $.
  $d t R $.
  $d t ph $.
  rmblcut.1 $e |- ( ph -> X e. RR ) $.
  rmblcut.2 $e |- ( ph -> R e. RR+ ) $.
  rmblcut.3 $e |- ( ph -> ( t e. ( X [,] ( X + ( R / 2 ) ) ) |-> ( F ` Z ) )
    e. L^1 ) $.
  rmblcut.4 $e |- ( ph -> ( t e. ( ( X + ( R / 2 ) ) [,] ( ( X + ( R / 2 ) ) +
    ( R / 2 ) ) ) |-> ( F ` Z ) ) e. L^1 ) $.
  $( An integral over a closed interval is the sum of the two half-length
    integrals, in the coordinates of the two child squares. $)
  rmblcut $p |- ( ph -> S. ( X [,] ( X + R ) ) ( F ` Z ) _d t = ( S. ( X [,] (
    X + ( R / 2 ) ) ) ( F ` Z ) _d t + S. ( ( X + ( R / 2 ) ) [,] ( ( X + ( R
    / 2 ) ) + ( R / 2 ) ) ) ( F ` Z ) _d t ) ) $=
    wph vt cX cX cR caddc co cicc co cZ cF cfv citg vt cX cX cR c2 cdiv co
      caddc co cicc co cZ cF cfv citg vt cX cR c2 cdiv co caddc co cX cR caddc
      co cicc co cZ cF cfv citg caddc co vt cX cX cR c2 cdiv co caddc co cicc
      co cZ cF cfv citg vt cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co
      cR c2 cdiv co caddc co cicc co cZ cF cfv citg caddc co wph vt cX cX cR
      c2 cdiv co caddc co cX cR caddc co cZ cF cfv cvv rmblcut.1 wph cX cR
      rmblcut.1 rmblcut.2 rmut039 wph cR cX rmblcut.1 rmblcut.2 rmblmidin wph
      vt cv cX cX cR caddc co cicc co wcel wa cZ cF fvexd rmblcut.3 wph vt cX
      cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co cR c2 cdiv co caddc co
      cicc co cZ cF cfv cmpt vt cX cR c2 cdiv co caddc co cX cR caddc co cicc
      co cZ cF cfv cmpt cibl wph vt cX cR c2 cdiv co caddc co cX cR c2 cdiv co
      caddc co cR c2 cdiv co caddc co cicc co cX cR c2 cdiv co caddc co cX cR
      caddc co cicc co cZ cF cfv wph cX cR c2 cdiv co caddc co cR c2 cdiv co
      caddc co cX cR caddc co cX cR c2 cdiv co caddc co cicc wph cR cX
      rmblcut.1 rmblcut.2 rmblend oveq2d mpteq1d rmblcut.4 eqeltrrd
      itgspliticc wph vt cX cR c2 cdiv co caddc co cX cR c2 cdiv co caddc co
      cR c2 cdiv co caddc co cicc co cZ cF cfv citg vt cX cR c2 cdiv co caddc
      co cX cR caddc co cicc co cZ cF cfv citg vt cX cX cR c2 cdiv co caddc co
      cicc co cZ cF cfv citg caddc wph vt cX cR c2 cdiv co caddc co cX cR c2
      cdiv co caddc co cR c2 cdiv co caddc co cicc co cX cR c2 cdiv co caddc
      co cX cR caddc co cicc co cZ cF cfv wph cX cR c2 cdiv co caddc co cR c2
      cdiv co caddc co cX cR caddc co cX cR c2 cdiv co caddc co cicc wph cR cX
      rmblcut.1 rmblcut.2 rmblend oveq2d itgeq1d oveq2d eqtr4d $.
$}

${
  $d t A $.
  $d t B $.
  $( A change to an equal fixed coordinate preserves this edge integral. $)
  rmblheq $p |- ( A = B -> S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. A ) ) )
    _d t = S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. B ) ) ) _d t ) $=
    cA cB wceq vt cX cX cR caddc co cicc co vt cv ci cA cmul co caddc co cF
      cfv vt cv ci cB cmul co caddc co cF cfv cA cB wceq vt cv ci cA cmul co
      caddc co vt cv ci cB cmul co caddc co cF cA cB wceq ci cA cmul co ci cB
      cmul co vt cv caddc cA cB ci cmul oveq2 oveq2d fveq2d itgeq2sdv $.
  $( A change to an equal fixed coordinate preserves this edge integral. $)
  rmblveq $p |- ( A = B -> S. ( Y [,] ( Y + R ) ) ( F ` ( A + ( _i x. t ) ) )
    _d t = S. ( Y [,] ( Y + R ) ) ( F ` ( B + ( _i x. t ) ) ) _d t ) $=
    cA cB wceq vt cY cY cR caddc co cicc co cA ci vt cv cmul co caddc co cF
      cfv cB ci vt cv cmul co caddc co cF cfv cA cB wceq cA ci vt cv cmul co
      caddc co cB ci vt cv cmul co caddc co cF cA cB ci vt cv cmul co caddc
      oveq1 fveq2d itgeq2sdv $.
$}
${
  rmut143.1 $e |- ( ph -> A = B ) $.
  rmut143.2 $e |- ( ph -> .|| = ./ ) $.
  $( Shared derivation using oveq12d, oveq2d. $)
  rmut143 $p |- ( ph -> ( A P ( C D .|| ) ) = ( B P ( C D ./ ) ) ) $=
    wph cA cB cC c.pa cD co cC c.dv cD co cP rmut143.1 wph c.pa c.dv cC cD
      rmut143.2 oveq2d oveq12d $.
$}


${
  rmbloreq.1 $e |- ( ph -> A = E ) $.
  rmbloreq.2 $e |- ( ph -> B = F ) $.
  rmbloreq.3 $e |- ( ph -> C = G ) $.
  rmbloreq.4 $e |- ( ph -> D = H ) $.
  $( Equal edge integrals give equal oriented sums. $)
  rmbloreq $p |- ( ph -> ( ( A - B ) + ( _i x. ( C - D ) ) ) = ( ( E - F ) + (
    _i x. ( G - H ) ) ) ) $=
    wph cA cB cmin co cE cF cmin co ci cC cD cmin co cmul cG cH cmin co caddc
      wph cA cE cB cF cmin rmbloreq.1 rmbloreq.2 oveq12d wph cC cG cD cH cmin
      rmbloreq.3 rmbloreq.4 oveq12d rmut143 $.
$}
