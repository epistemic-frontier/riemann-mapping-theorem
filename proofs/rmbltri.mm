${
  rmblbetween.1 $e |- ( ph -> A e. RR ) $.
  rmblbetween.2 $e |- ( ph -> B e. RR ) $.
  rmblbetween.3 $e |- ( ph -> C e. RR ) $.
  rmblbetween.4 $e |- ( ph -> A <_ B ) $.
  rmblbetween.5 $e |- ( ph -> B <_ C ) $.
  $( A point between the endpoints lies in their closed interval. $)
  rmblbetween $p |- ( ph -> B e. ( A [,] C ) ) $=
    wph cB cA cC cicc co wcel cB cr wcel cA cB cle wbr cB cC cle wbr w3a wph
      cB cr wcel cA cB cle wbr cB cC cle wbr rmblbetween.2 rmblbetween.4
      rmblbetween.5 3jca wph cA cr wcel cC cr wcel cB cA cC cicc co wcel cB cr
      wcel cA cB cle wbr cB cC cle wbr w3a wb rmblbetween.1 rmblbetween.3 cA
      cC cB elicc2 syl2anc mpbird $.
$}

${
  $d t ph $.
  $d t A $.
  $d t B $.
  $d t C $.
  rmblglue.1 $e |- ( ph -> A e. RR ) $.
  rmblglue.2 $e |- ( ph -> B e. RR ) $.
  rmblglue.3 $e |- ( ph -> C e. RR ) $.
  rmblglue.4 $e |- ( ph -> A <_ B ) $.
  rmblglue.5 $e |- ( ph -> B <_ C ) $.
  rmblglue.6 $e |- ( ph -> ( t e. ( A [,] B ) |-> ( F ` Z ) ) e. L^1 ) $.
  rmblglue.7 $e |- ( ph -> ( t e. ( B [,] C ) |-> ( F ` Z ) ) e. L^1 ) $.
  $( Integrability on adjacent closed intervals implies integrability on their
    union. The common endpoint has zero outer measure. $)
  rmblglue $p |- ( ph -> ( t e. ( A [,] C ) |-> ( F ` Z ) ) e. L^1 ) $=
    wph vt cA cB cicc co cB cC cicc co cZ cF cfv cA cC cicc co wph cA cB cicc
      co cB cC cicc co cin covol cB csn cc0 wph cA cxr wcel cB cxr wcel cC cxr
      wcel w3a cA cB cle wbr cB cC cle wbr wa cA cB cicc co cB cC cicc co cin
      cB csn wceq wph cA cxr wcel cB cxr wcel cC cxr wcel wph cA rmblglue.1
      rexrd wph cB rmblglue.2 rexrd wph cC rmblglue.3 rexrd 3jca wph cA cB cle
      wbr cB cC cle wbr rmblglue.4 rmblglue.5 jca cA cB cC iccintsng syl2anc
      wph cB cr wcel cB csn covol cfv cc0 wceq rmblglue.2 cB ovolsn syl
      rmctrl217 wph cA cr wcel cC cr wcel cB cA cC cicc co wcel cA cC cicc co
      cA cB cicc co cB cC cicc co cun wceq rmblglue.1 rmblglue.3 wph cA cB cC
      rmblglue.1 rmblglue.2 rmblglue.3 rmblglue.4 rmblglue.5 rmblbetween cA cC
      cB iccsplit syl3anc wph vt cv cA cC cicc co wcel wa wph vt cv cA cB cicc
      co wcel vt cv cB cC cicc co wcel wo cZ cF cfv cc wcel wph vt cv cA cC
      cicc co wcel simpl wph vt cv cA cC cicc co wcel wa vt cv cA cB cicc co
      cB cC cicc co cun wcel vt cv cA cB cicc co wcel vt cv cB cC cicc co wcel
      wo wph vt cv cA cC cicc co wcel wa vt cv cA cC cicc co cA cB cicc co cB
      cC cicc co cun wph vt cv cA cC cicc co wcel simpr wph cA cC cicc co cA
      cB cicc co cB cC cicc co cun wceq vt cv cA cC cicc co wcel wph cA cr
      wcel cC cr wcel cB cA cC cicc co wcel cA cC cicc co cA cB cicc co cB cC
      cicc co cun wceq rmblglue.1 rmblglue.3 wph cA cB cC rmblglue.1
      rmblglue.2 rmblglue.3 rmblglue.4 rmblglue.5 rmblbetween cA cC cB
      iccsplit syl3anc adantr eleqtrd vt cv cA cB cicc co cB cC cicc co elun
      sylib wph vt cv cA cB cicc co wcel cZ cF cfv cc wcel vt cv cB cC cicc co
      wcel wph vt cA cB cicc co cZ cF cfv cvv wph vt cA cB cicc co cZ cF cfv
      cmpt cibl wcel vt cA cB cicc co cZ cF cfv cmpt cmbf wcel rmblglue.6 vt
      cA cB cicc co cZ cF cfv cmpt iblmbf syl wph vt cv cA cB cicc co wcel wa
      cZ cF fvexd mbfmptcl wph vt cB cC cicc co cZ cF cfv cvv wph vt cB cC
      cicc co cZ cF cfv cmpt cibl wcel vt cB cC cicc co cZ cF cfv cmpt cmbf
      wcel rmblglue.7 vt cB cC cicc co cZ cF cfv cmpt iblmbf syl wph vt cv cB
      cC cicc co wcel wa cZ cF fvexd mbfmptcl jaodan syl2anc rmblglue.6
      rmblglue.7 iblsplit $.
$}

${
  rmbltripos.1 $e |- ( ph -> X e. RR ) $.
  rmbltripos.2 $e |- ( ph -> H e. RR+ ) $.
  rmbltripos.3 $e |- ( ph -> ( ( H + H ) + H ) = T ) $.
  $( Three equal consecutive steps reach the original endpoint. $)
  rmbltripos $p |- ( ph -> ( ( ( X + H ) + H ) + H ) = ( X + T ) ) $=
    wph cX cH caddc co cH caddc co cH caddc co cX cH cH caddc co cH caddc co
      caddc co cX cT caddc co wph cX cH caddc co cH caddc co cH caddc cX cH cH
      caddc co caddc co cX cH cH caddc co cH caddc co caddc co wph cX cH cH
      wph cX rmbltripos.1 recnd wph cH rmbltripos.2 rpcnd wph cH rmbltripos.2
      rpcnd addassd wph cX cH cH caddc co cH wph cX rmbltripos.1 recnd wph cH
      cH wph cH rmbltripos.2 rpcnd wph cH rmbltripos.2 rpcnd addcld wph cH
      rmbltripos.2 rpcnd addassd rmut248 wph cH cH caddc co cH caddc co cT cX
      caddc rmbltripos.3 oveq2d eqtrd $.
$}

${
  $d t ph $.
  $d t H $.
  $d t T $.
  $d t X $.
  rmbltri.1 $e |- ( ph -> X e. RR ) $.
  rmbltri.2 $e |- ( ph -> H e. RR+ ) $.
  rmbltri.3 $e |- ( ph -> ( ( H + H ) + H ) = T ) $.
  rmbltri.4 $e |- ( ph -> ( t e. ( X [,] ( X + H ) ) |-> ( F ` Z ) ) e. L^1 )
    $.
  rmbltri.5 $e |- ( ph -> ( t e. ( ( X + H ) [,] ( ( X + H ) + H ) ) |-> ( F `
    Z ) ) e. L^1 ) $.
  rmbltri.6 $e |- ( ph -> ( t e. ( ( ( X + H ) + H ) [,] ( ( ( X + H ) + H ) +
    H ) ) |-> ( F ` Z ) ) e. L^1 ) $.
  $( Split an integral into three consecutive equal pieces. $)
  rmbltri $p |- ( ph -> S. ( X [,] ( X + T ) ) ( F ` Z ) _d t = ( ( S. ( X [,]
    ( X + H ) ) ( F ` Z ) _d t + S. ( ( X + H ) [,] ( ( X + H ) + H ) ) ( F `
    Z ) _d t ) + S. ( ( ( X + H ) + H ) [,] ( ( ( X + H ) + H ) + H ) ) ( F `
    Z ) _d t ) ) $=
    wph vt cX cX cH caddc co cH caddc co cH caddc co cicc co cZ cF cfv citg vt
      cX cX cH caddc co cH caddc co cicc co cZ cF cfv citg vt cX cH caddc co
      cH caddc co cX cH caddc co cH caddc co cH caddc co cicc co cZ cF cfv
      citg caddc co vt cX cX cT caddc co cicc co cZ cF cfv citg vt cX cX cH
      caddc co cicc co cZ cF cfv citg vt cX cH caddc co cX cH caddc co cH
      caddc co cicc co cZ cF cfv citg caddc co vt cX cH caddc co cH caddc co
      cX cH caddc co cH caddc co cH caddc co cicc co cZ cF cfv citg caddc co
      wph vt cX cX cH caddc co cH caddc co cX cH caddc co cH caddc co cH caddc
      co cZ cF cfv cvv rmbltri.1 wph cX cH caddc co cH caddc co cH wph cX cH
      caddc co cH wph cX cH rmbltri.1 rmbltri.2 rmut039 rmbltri.2 rmut039
      rmbltri.2 rmut039 wph cX cX cH caddc co cH caddc co cX cH caddc co cH
      caddc co cH caddc co rmbltri.1 wph cX cH caddc co cH wph cX cH rmbltri.1
      rmbltri.2 rmut039 rmbltri.2 rmut039 wph cX cH caddc co cH caddc co cH
      wph cX cH caddc co cH wph cX cH rmbltri.1 rmbltri.2 rmut039 rmbltri.2
      rmut039 rmbltri.2 rmut039 wph cX cX cH caddc co cX cH caddc co cH caddc
      co rmbltri.1 wph cX cH rmbltri.1 rmbltri.2 rmut039 wph cX cH caddc co cH
      wph cX cH rmbltri.1 rmbltri.2 rmut039 rmbltri.2 rmut039 wph cc0 cH cle
      wbr cX cX cH caddc co cle wbr wph cH rmbltri.2 rpge0d wph cX cH
      rmbltri.1 wph cH rmbltri.2 rpred addge01d mpbid wph cc0 cH cle wbr cX cH
      caddc co cX cH caddc co cH caddc co cle wbr wph cH rmbltri.2 rpge0d wph
      cX cH caddc co cH wph cX cH rmbltri.1 rmbltri.2 rmut039 wph cH rmbltri.2
      rpred addge01d mpbid letrd wph cc0 cH cle wbr cX cH caddc co cH caddc co
      cX cH caddc co cH caddc co cH caddc co cle wbr wph cH rmbltri.2 rpge0d
      wph cX cH caddc co cH caddc co cH wph cX cH caddc co cH wph cX cH
      rmbltri.1 rmbltri.2 rmut039 rmbltri.2 rmut039 wph cH rmbltri.2 rpred
      addge01d mpbid rmblbetween wph vt cv cX cX cH caddc co cH caddc co cH
      caddc co cicc co wcel wa cZ cF fvexd wph vt cX cX cH caddc co cX cH
      caddc co cH caddc co cF cZ rmbltri.1 wph cX cH rmbltri.1 rmbltri.2
      rmut039 wph cX cH caddc co cH wph cX cH rmbltri.1 rmbltri.2 rmut039
      rmbltri.2 rmut039 wph cc0 cH cle wbr cX cX cH caddc co cle wbr wph cH
      rmbltri.2 rpge0d wph cX cH rmbltri.1 wph cH rmbltri.2 rpred addge01d
      mpbid wph cc0 cH cle wbr cX cH caddc co cX cH caddc co cH caddc co cle
      wbr wph cH rmbltri.2 rpge0d wph cX cH caddc co cH wph cX cH rmbltri.1
      rmbltri.2 rmut039 wph cH rmbltri.2 rpred addge01d mpbid rmbltri.4
      rmbltri.5 rmblglue rmbltri.6 itgspliticc wph vt cX cX cH caddc co cH
      caddc co cH caddc co cicc co cX cX cT caddc co cicc co cZ cF cfv wph cX
      cH caddc co cH caddc co cH caddc co cX cT caddc co cX cicc wph cT cH cX
      rmbltri.1 rmbltri.2 rmbltri.3 rmbltripos oveq2d itgeq1d wph vt cX cX cH
      caddc co cH caddc co cicc co cZ cF cfv citg vt cX cX cH caddc co cicc co
      cZ cF cfv citg vt cX cH caddc co cX cH caddc co cH caddc co cicc co cZ
      cF cfv citg caddc co vt cX cH caddc co cH caddc co cX cH caddc co cH
      caddc co cH caddc co cicc co cZ cF cfv citg caddc wph vt cX cX cH caddc
      co cX cH caddc co cH caddc co cZ cF cfv cvv rmbltri.1 wph cX cH caddc co
      cH wph cX cH rmbltri.1 rmbltri.2 rmut039 rmbltri.2 rmut039 wph cX cX cH
      caddc co cX cH caddc co cH caddc co rmbltri.1 wph cX cH rmbltri.1
      rmbltri.2 rmut039 wph cX cH caddc co cH wph cX cH rmbltri.1 rmbltri.2
      rmut039 rmbltri.2 rmut039 wph cc0 cH cle wbr cX cX cH caddc co cle wbr
      wph cH rmbltri.2 rpge0d wph cX cH rmbltri.1 wph cH rmbltri.2 rpred
      addge01d mpbid wph cc0 cH cle wbr cX cH caddc co cX cH caddc co cH caddc
      co cle wbr wph cH rmbltri.2 rpge0d wph cX cH caddc co cH wph cX cH
      rmbltri.1 rmbltri.2 rmut039 wph cH rmbltri.2 rpred addge01d mpbid
      rmblbetween wph vt cv cX cX cH caddc co cH caddc co cicc co wcel wa cZ
      cF fvexd rmbltri.4 rmbltri.5 itgspliticc oveq1d 3eqtr3d $.
$}
${
  $d .+ x $.
  $d ./ x $.
  $d ./ y $.
  $d .|| y $.
  $d A x $.
  $d A y $.
  $d B x $.
  $d B y $.
  $d C y $.
  $d D x $.
  $d D y $.
  $d P x $.
  $d ph x $.
  $d x y $.
  rmcs011.1 $e |- ( ph -> A e. RR ) $.
  rmcs011.2 $e |- ( ph -> ./ e. RR+ ) $.
  rmcs011.3 $e |- ( ph -> ( ( ./ + ./ ) + ./ ) = B ) $.
  rmcs011.4 $e |- ( y = x -> ( P + ( _i x. .+ ) ) = ( C + ( _i x. .|| ) ) ) $.
  rmcs011.5 $e |- ( ph -> ( y e. ( A [,] ( A + ./ ) ) |-> ( D ` ( P + ( _i x.
    .+ ) ) ) ) e. L^1 ) $.
  rmcs011.6 $e |- ( ph -> ( y e. ( ( A + ./ ) [,] ( ( A + ./ ) + ./ ) ) |-> (
    D ` ( P + ( _i x. .+ ) ) ) ) e. L^1 ) $.
  rmcs011.7 $e |- ( ph -> ( y e. ( ( ( A + ./ ) + ./ ) [,] ( ( ( A + ./ ) + ./
    ) + ./ ) ) |-> ( D ` ( P + ( _i x. .+ ) ) ) ) e. L^1 ) $.
  $( Shared derivation using 3eqtr4d, rmbltri, eqeltrrd, a1i, cbvmptv. $)
  rmcs011 $p |- ( ph -> S. ( A [,] ( A + B ) ) ( D ` ( P + ( _i x. .+ ) ) ) _d
    y = ( ( S. ( A [,] ( A + ./ ) ) ( D ` ( P + ( _i x. .+ ) ) ) _d y + S. ( (
    A + ./ ) [,] ( ( A + ./ ) + ./ ) ) ( D ` ( P + ( _i x. .+ ) ) ) _d y ) +
    S. ( ( ( A + ./ ) + ./ ) [,] ( ( ( A + ./ ) + ./ ) + ./ ) ) ( D ` ( P + (
    _i x. .+ ) ) ) _d y ) ) $=
    wph vx cA cA cB caddc co cicc co cC ci c.pa cmul co caddc co cD cfv citg
      vx cA cA c.dv caddc co cicc co cC ci c.pa cmul co caddc co cD cfv citg
      vx cA c.dv caddc co cA c.dv caddc co c.dv caddc co cicc co cC ci c.pa
      cmul co caddc co cD cfv citg caddc co vx cA c.dv caddc co c.dv caddc co
      cA c.dv caddc co c.dv caddc co c.dv caddc co cicc co cC ci c.pa cmul co
      caddc co cD cfv citg caddc co vy cA cA cB caddc co cicc co cP ci c.pl
      cmul co caddc co cD cfv citg vy cA cA c.dv caddc co cicc co cP ci c.pl
      cmul co caddc co cD cfv citg vy cA c.dv caddc co cA c.dv caddc co c.dv
      caddc co cicc co cP ci c.pl cmul co caddc co cD cfv citg caddc co vy cA
      c.dv caddc co c.dv caddc co cA c.dv caddc co c.dv caddc co c.dv caddc co
      cicc co cP ci c.pl cmul co caddc co cD cfv citg caddc co wph vx cB cD
      c.dv cA cC ci c.pa cmul co caddc co rmcs011.1 rmcs011.2 rmcs011.3 wph vy
      cA cA c.dv caddc co cicc co cP ci c.pl cmul co caddc co cD cfv cmpt vx
      cA cA c.dv caddc co cicc co cC ci c.pa cmul co caddc co cD cfv cmpt cibl
      vy cA cA c.dv caddc co cicc co cP ci c.pl cmul co caddc co cD cfv cmpt
      vx cA cA c.dv caddc co cicc co cC ci c.pa cmul co caddc co cD cfv cmpt
      wceq wph vy vx cA cA c.dv caddc co cicc co cP ci c.pl cmul co caddc co
      cD cfv cC ci c.pa cmul co caddc co cD cfv vy cv vx cv wceq cP ci c.pl
      cmul co caddc co cC ci c.pa cmul co caddc co cD rmcs011.4 fveq2d cbvmptv
      a1i rmcs011.5 eqeltrrd wph vy cA c.dv caddc co cA c.dv caddc co c.dv
      caddc co cicc co cP ci c.pl cmul co caddc co cD cfv cmpt vx cA c.dv
      caddc co cA c.dv caddc co c.dv caddc co cicc co cC ci c.pa cmul co caddc
      co cD cfv cmpt cibl vy cA c.dv caddc co cA c.dv caddc co c.dv caddc co
      cicc co cP ci c.pl cmul co caddc co cD cfv cmpt vx cA c.dv caddc co cA
      c.dv caddc co c.dv caddc co cicc co cC ci c.pa cmul co caddc co cD cfv
      cmpt wceq wph vy vx cA c.dv caddc co cA c.dv caddc co c.dv caddc co cicc
      co cP ci c.pl cmul co caddc co cD cfv cC ci c.pa cmul co caddc co cD cfv
      vy cv vx cv wceq cP ci c.pl cmul co caddc co cC ci c.pa cmul co caddc co
      cD rmcs011.4 fveq2d cbvmptv a1i rmcs011.6 eqeltrrd wph vy cA c.dv caddc
      co c.dv caddc co cA c.dv caddc co c.dv caddc co c.dv caddc co cicc co cP
      ci c.pl cmul co caddc co cD cfv cmpt vx cA c.dv caddc co c.dv caddc co
      cA c.dv caddc co c.dv caddc co c.dv caddc co cicc co cC ci c.pa cmul co
      caddc co cD cfv cmpt cibl vy cA c.dv caddc co c.dv caddc co cA c.dv
      caddc co c.dv caddc co c.dv caddc co cicc co cP ci c.pl cmul co caddc co
      cD cfv cmpt vx cA c.dv caddc co c.dv caddc co cA c.dv caddc co c.dv
      caddc co c.dv caddc co cicc co cC ci c.pa cmul co caddc co cD cfv cmpt
      wceq wph vy vx cA c.dv caddc co c.dv caddc co cA c.dv caddc co c.dv
      caddc co c.dv caddc co cicc co cP ci c.pl cmul co caddc co cD cfv cC ci
      c.pa cmul co caddc co cD cfv vy cv vx cv wceq cP ci c.pl cmul co caddc
      co cC ci c.pa cmul co caddc co cD rmcs011.4 fveq2d cbvmptv a1i rmcs011.7
      eqeltrrd rmbltri vy cA cA cB caddc co cicc co cP ci c.pl cmul co caddc
      co cD cfv citg vx cA cA cB caddc co cicc co cC ci c.pa cmul co caddc co
      cD cfv citg wceq wph vy vx cA cA cB caddc co cicc co cP ci c.pl cmul co
      caddc co cD cfv cC ci c.pa cmul co caddc co cD cfv vy cv vx cv wceq cP
      ci c.pl cmul co caddc co cC ci c.pa cmul co caddc co cD rmcs011.4 fveq2d
      cbvitgv a1i wph vy cA cA c.dv caddc co cicc co cP ci c.pl cmul co caddc
      co cD cfv citg vy cA c.dv caddc co cA c.dv caddc co c.dv caddc co cicc
      co cP ci c.pl cmul co caddc co cD cfv citg caddc co vx cA cA c.dv caddc
      co cicc co cC ci c.pa cmul co caddc co cD cfv citg vx cA c.dv caddc co
      cA c.dv caddc co c.dv caddc co cicc co cC ci c.pa cmul co caddc co cD
      cfv citg caddc co vy cA c.dv caddc co c.dv caddc co cA c.dv caddc co
      c.dv caddc co c.dv caddc co cicc co cP ci c.pl cmul co caddc co cD cfv
      citg vx cA c.dv caddc co c.dv caddc co cA c.dv caddc co c.dv caddc co
      c.dv caddc co cicc co cC ci c.pa cmul co caddc co cD cfv citg caddc wph
      vy cA cA c.dv caddc co cicc co cP ci c.pl cmul co caddc co cD cfv citg
      vx cA cA c.dv caddc co cicc co cC ci c.pa cmul co caddc co cD cfv citg
      vy cA c.dv caddc co cA c.dv caddc co c.dv caddc co cicc co cP ci c.pl
      cmul co caddc co cD cfv citg vx cA c.dv caddc co cA c.dv caddc co c.dv
      caddc co cicc co cC ci c.pa cmul co caddc co cD cfv citg caddc vy cA cA
      c.dv caddc co cicc co cP ci c.pl cmul co caddc co cD cfv citg vx cA cA
      c.dv caddc co cicc co cC ci c.pa cmul co caddc co cD cfv citg wceq wph
      vy vx cA cA c.dv caddc co cicc co cP ci c.pl cmul co caddc co cD cfv cC
      ci c.pa cmul co caddc co cD cfv vy cv vx cv wceq cP ci c.pl cmul co
      caddc co cC ci c.pa cmul co caddc co cD rmcs011.4 fveq2d cbvitgv a1i vy
      cA c.dv caddc co cA c.dv caddc co c.dv caddc co cicc co cP ci c.pl cmul
      co caddc co cD cfv citg vx cA c.dv caddc co cA c.dv caddc co c.dv caddc
      co cicc co cC ci c.pa cmul co caddc co cD cfv citg wceq wph vy vx cA
      c.dv caddc co cA c.dv caddc co c.dv caddc co cicc co cP ci c.pl cmul co
      caddc co cD cfv cC ci c.pa cmul co caddc co cD cfv vy cv vx cv wceq cP
      ci c.pl cmul co caddc co cC ci c.pa cmul co caddc co cD rmcs011.4 fveq2d
      cbvitgv a1i oveq12d vy cA c.dv caddc co c.dv caddc co cA c.dv caddc co
      c.dv caddc co c.dv caddc co cicc co cP ci c.pl cmul co caddc co cD cfv
      citg vx cA c.dv caddc co c.dv caddc co cA c.dv caddc co c.dv caddc co
      c.dv caddc co cicc co cC ci c.pa cmul co caddc co cD cfv citg wceq wph
      vy vx cA c.dv caddc co c.dv caddc co cA c.dv caddc co c.dv caddc co c.dv
      caddc co cicc co cP ci c.pl cmul co caddc co cD cfv cC ci c.pa cmul co
      caddc co cD cfv vy cv vx cv wceq cP ci c.pl cmul co caddc co cC ci c.pa
      cmul co caddc co cD rmcs011.4 fveq2d cbvitgv a1i oveq12d 3eqtr4d $.
$}


${
  $d t u $.
  $d t F $.
  $d u F $.
  $d u X $.
  $d u Y $.
  $d u T $.
  $d u H $.
  $d u ph $.
  $d t X $.
  $d t Y $.
  $d t H $.
  $d t T $.
  rmbltrih.1 $e |- ( ph -> X e. RR ) $.
  rmbltrih.2 $e |- ( ph -> H e. RR+ ) $.
  rmbltrih.3 $e |- ( ph -> ( ( H + H ) + H ) = T ) $.
  rmbltrih.4 $e |- ( ph -> ( t e. ( X [,] ( X + H ) ) |-> ( F ` ( t + ( _i x.
    Y ) ) ) ) e. L^1 ) $.
  rmbltrih.5 $e |- ( ph -> ( t e. ( ( X + H ) [,] ( ( X + H ) + H ) ) |-> ( F
    ` ( t + ( _i x. Y ) ) ) ) e. L^1 ) $.
  rmbltrih.6 $e |- ( ph -> ( t e. ( ( ( X + H ) + H ) [,] ( ( ( X + H ) + H )
    + H ) ) |-> ( F ` ( t + ( _i x. Y ) ) ) ) e. L^1 ) $.
  $( Three consecutive integrable parts give the corresponding integral over
    the entire edge. $)
  rmbltrih $p |- ( ph -> S. ( X [,] ( X + T ) ) ( F ` ( t + ( _i x. Y ) ) ) _d
    t = ( ( S. ( X [,] ( X + H ) ) ( F ` ( t + ( _i x. Y ) ) ) _d t + S. ( ( X
    + H ) [,] ( ( X + H ) + H ) ) ( F ` ( t + ( _i x. Y ) ) ) _d t ) + S. ( (
    ( X + H ) + H ) [,] ( ( ( X + H ) + H ) + H ) ) ( F ` ( t + ( _i x. Y ) )
    ) _d t ) ) $=
    wph vu vt cX cT vu cv cY cF cH vt cv cY rmbltrih.1 rmbltrih.2 rmbltrih.3
      vt cv vu cv ci cY cmul co caddc oveq1 rmbltrih.4 rmbltrih.5 rmbltrih.6
      rmcs011 $.
$}

${
  $d t u $.
  $d t F $.
  $d u F $.
  $d u X $.
  $d u Y $.
  $d u T $.
  $d u H $.
  $d u ph $.
  $d t X $.
  $d t Y $.
  $d t H $.
  $d t T $.
  rmbltriv.1 $e |- ( ph -> X e. RR ) $.
  rmbltriv.2 $e |- ( ph -> H e. RR+ ) $.
  rmbltriv.3 $e |- ( ph -> ( ( H + H ) + H ) = T ) $.
  rmbltriv.4 $e |- ( ph -> ( t e. ( X [,] ( X + H ) ) |-> ( F ` ( Y + ( _i x.
    t ) ) ) ) e. L^1 ) $.
  rmbltriv.5 $e |- ( ph -> ( t e. ( ( X + H ) [,] ( ( X + H ) + H ) ) |-> ( F
    ` ( Y + ( _i x. t ) ) ) ) e. L^1 ) $.
  rmbltriv.6 $e |- ( ph -> ( t e. ( ( ( X + H ) + H ) [,] ( ( ( X + H ) + H )
    + H ) ) |-> ( F ` ( Y + ( _i x. t ) ) ) ) e. L^1 ) $.
  $( Three consecutive integrable parts give the corresponding integral over
    the entire edge. $)
  rmbltriv $p |- ( ph -> S. ( X [,] ( X + T ) ) ( F ` ( Y + ( _i x. t ) ) ) _d
    t = ( ( S. ( X [,] ( X + H ) ) ( F ` ( Y + ( _i x. t ) ) ) _d t + S. ( ( X
    + H ) [,] ( ( X + H ) + H ) ) ( F ` ( Y + ( _i x. t ) ) ) _d t ) + S. ( (
    ( X + H ) + H ) [,] ( ( ( X + H ) + H ) + H ) ) ( F ` ( Y + ( _i x. t ) )
    ) _d t ) ) $=
    wph vu vt cX cT cY vu cv cF cH cY vt cv rmbltriv.1 rmbltriv.2 rmbltriv.3
      vt cv vu cv wceq ci vt cv cmul co ci vu cv cmul co cY caddc vt cv vu cv
      ci cmul oveq2 oveq2d rmbltriv.4 rmbltriv.5 rmbltriv.6 rmcs011 $.
$}
