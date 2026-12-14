${
  rmexinterval.1 $e |- ( ph -> X e. RR ) $.
  rmexinterval.2 $e |- ( ph -> R e. RR+ ) $.
  $( Endpoints of an interval of positive length are ordered. $)
  rmexintle $p |- ( ph -> X <_ ( X + R ) ) $=
    wph cX cX cR caddc co rmexinterval.1 wph cX cR rmexinterval.1 wph cR
      rmexinterval.2 rpred readdcld wph cX cR rmexinterval.1 rmexinterval.2
      ltaddrpd ltled $.
  rmexintlo $p |- ( ph -> X e. ( X [,] ( X + R ) ) ) $=
    wph cX cxr wcel cX cR caddc co cxr wcel cX cX cR caddc co cle wbr cX cX cX
      cR caddc co cicc co wcel wph cX rmexinterval.1 rexrd wph cX cR caddc co
      wph cX cR rmexinterval.1 wph cR rmexinterval.2 rpred readdcld rexrd wph
      cR cX rmexinterval.1 rmexinterval.2 rmexintle cX cX cR caddc co lbicc2
      syl3anc $.
  rmexinthi $p |- ( ph -> ( X + R ) e. ( X [,] ( X + R ) ) ) $=
    wph cX cxr wcel cX cR caddc co cxr wcel cX cX cR caddc co cle wbr cX cR
      caddc co cX cX cR caddc co cicc co wcel wph cX rmexinterval.1 rexrd wph
      cX cR caddc co wph cX cR rmexinterval.1 wph cR rmexinterval.2 rpred
      readdcld rexrd wph cR cX rmexinterval.1 rmexinterval.2 rmexintle cX cX
      cR caddc co ubicc2 syl3anc $.
$}

${
  $d t z $.
  $d t X $.
  $d t Y $.
  $d t R $.
  $d z X $.
  $d z Y $.
  $d z R $.
  $d t A $.
  rmexqedge.1 $e |- ( ph -> X e. RR ) $.
  rmexqedge.2 $e |- ( ph -> Y e. RR ) $.
  rmexqedge.3 $e |- ( ph -> R e. RR+ ) $.
  $( The entire parametrized edge lies in the square. $)
  rmexqedge1 $p |- ( ph -> A. t e. ( X [,] ( X + R ) ) ( t + ( _i x. Y ) ) e.
    { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R ) ) /\ ( Im ` z ) e. ( Y [,] (
    Y + R ) ) ) } ) $=
    wph cX cr wcel cY cr wcel cR crp wcel w3a vt cv ci cY cmul co caddc co vz
      cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc
      co cicc co wcel wa vz cc crab wcel vt cX cX cR caddc co cicc co wral wph
      cX cr wcel cY cr wcel cR crp wcel rmexqedge.1 rmexqedge.2 rmexqedge.3
      3jca cX cr wcel cY cr wcel cR crp wcel w3a vt cv ci cY cmul co caddc co
      vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab wcel vt cX cX cR caddc co cicc co cX
      cr wcel cY cr wcel cR crp wcel w3a vt cv cX cX cR caddc co cicc co wcel
      wa vz cR vt cv cY cX cY cX cr wcel cY cr wcel cR crp wcel w3a cX cr wcel
      vt cv cX cX cR caddc co cicc co wcel cX cr wcel cY cr wcel cR crp wcel
      simp1 adantr cX cr wcel cY cr wcel cR crp wcel w3a cY cr wcel vt cv cX
      cX cR caddc co cicc co wcel cX cr wcel cY cr wcel cR crp wcel simp2
      adantr cX cr wcel cY cr wcel cR crp wcel w3a cR crp wcel vt cv cX cX cR
      caddc co cicc co wcel cX cr wcel cY cr wcel cR crp wcel simp3 adantr cX
      cr wcel cY cr wcel cR crp wcel w3a vt cv cX cX cR caddc co cicc co wcel
      simpr cX cr wcel cY cr wcel cR crp wcel w3a cY cY cY cR caddc co cicc co
      wcel vt cv cX cX cR caddc co cicc co wcel cX cr wcel cY cr wcel cR crp
      wcel w3a cR cY cX cr wcel cY cr wcel cR crp wcel simp2 cX cr wcel cY cr
      wcel cR crp wcel simp3 rmexintlo adantr rmrtsqpt ralrimiva syl $.
  $( The entire parametrized edge lies in the square. $)
  rmexqedge2 $p |- ( ph -> A. t e. ( X [,] ( X + R ) ) ( t + ( _i x. ( Y + R )
    ) ) e. { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R ) ) /\ ( Im ` z ) e. (
    Y [,] ( Y + R ) ) ) } ) $=
    wph cX cr wcel cY cr wcel cR crp wcel w3a vt cv ci cY cR caddc co cmul co
      caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY
      cY cR caddc co cicc co wcel wa vz cc crab wcel vt cX cX cR caddc co cicc
      co wral wph cX cr wcel cY cr wcel cR crp wcel rmexqedge.1 rmexqedge.2
      rmexqedge.3 3jca cX cr wcel cY cr wcel cR crp wcel w3a vt cv ci cY cR
      caddc co cmul co caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel
      vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel vt cX cX
      cR caddc co cicc co cX cr wcel cY cr wcel cR crp wcel w3a vt cv cX cX cR
      caddc co cicc co wcel wa vz cR vt cv cY cR caddc co cX cY cX cr wcel cY
      cr wcel cR crp wcel w3a cX cr wcel vt cv cX cX cR caddc co cicc co wcel
      cX cr wcel cY cr wcel cR crp wcel simp1 adantr cX cr wcel cY cr wcel cR
      crp wcel w3a cY cr wcel vt cv cX cX cR caddc co cicc co wcel cX cr wcel
      cY cr wcel cR crp wcel simp2 adantr cX cr wcel cY cr wcel cR crp wcel
      w3a cR crp wcel vt cv cX cX cR caddc co cicc co wcel cX cr wcel cY cr
      wcel cR crp wcel simp3 adantr cX cr wcel cY cr wcel cR crp wcel w3a vt
      cv cX cX cR caddc co cicc co wcel simpr cX cr wcel cY cr wcel cR crp
      wcel w3a cY cR caddc co cY cY cR caddc co cicc co wcel vt cv cX cX cR
      caddc co cicc co wcel cX cr wcel cY cr wcel cR crp wcel w3a cR cY cX cr
      wcel cY cr wcel cR crp wcel simp2 cX cr wcel cY cr wcel cR crp wcel
      simp3 rmexinthi adantr rmrtsqpt ralrimiva syl $.
  $( The entire parametrized edge lies in the square. $)
  rmexqedge3 $p |- ( ph -> A. t e. ( Y [,] ( Y + R ) ) ( ( X + R ) + ( _i x. t
    ) ) e. { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R ) ) /\ ( Im ` z ) e. (
    Y [,] ( Y + R ) ) ) } ) $=
    wph cX cr wcel cY cr wcel cR crp wcel w3a cX cR caddc co ci vt cv cmul co
      caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY
      cY cR caddc co cicc co wcel wa vz cc crab wcel vt cY cY cR caddc co cicc
      co wral wph cX cr wcel cY cr wcel cR crp wcel rmexqedge.1 rmexqedge.2
      rmexqedge.3 3jca cX cr wcel cY cr wcel cR crp wcel w3a cX cR caddc co ci
      vt cv cmul co caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel vz
      cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel vt cY cY cR
      caddc co cicc co cX cr wcel cY cr wcel cR crp wcel w3a vt cv cY cY cR
      caddc co cicc co wcel wa vz cR cX cR caddc co vt cv cX cY cX cr wcel cY
      cr wcel cR crp wcel w3a cX cr wcel vt cv cY cY cR caddc co cicc co wcel
      cX cr wcel cY cr wcel cR crp wcel simp1 adantr cX cr wcel cY cr wcel cR
      crp wcel w3a cY cr wcel vt cv cY cY cR caddc co cicc co wcel cX cr wcel
      cY cr wcel cR crp wcel simp2 adantr cX cr wcel cY cr wcel cR crp wcel
      w3a cR crp wcel vt cv cY cY cR caddc co cicc co wcel cX cr wcel cY cr
      wcel cR crp wcel simp3 adantr cX cr wcel cY cr wcel cR crp wcel w3a cX
      cR caddc co cX cX cR caddc co cicc co wcel vt cv cY cY cR caddc co cicc
      co wcel cX cr wcel cY cr wcel cR crp wcel w3a cR cX cX cr wcel cY cr
      wcel cR crp wcel simp1 cX cr wcel cY cr wcel cR crp wcel simp3 rmexinthi
      adantr cX cr wcel cY cr wcel cR crp wcel w3a vt cv cY cY cR caddc co
      cicc co wcel simpr rmrtsqpt ralrimiva syl $.
  $( The entire parametrized edge lies in the square. $)
  rmexqedge4 $p |- ( ph -> A. t e. ( Y [,] ( Y + R ) ) ( X + ( _i x. t ) ) e.
    { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R ) ) /\ ( Im ` z ) e. ( Y [,] (
    Y + R ) ) ) } ) $=
    wph cX cr wcel cY cr wcel cR crp wcel w3a cX ci vt cv cmul co caddc co vz
      cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc
      co cicc co wcel wa vz cc crab wcel vt cY cY cR caddc co cicc co wral wph
      cX cr wcel cY cr wcel cR crp wcel rmexqedge.1 rmexqedge.2 rmexqedge.3
      3jca cX cr wcel cY cr wcel cR crp wcel w3a cX ci vt cv cmul co caddc co
      vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab wcel vt cY cY cR caddc co cicc co cX
      cr wcel cY cr wcel cR crp wcel w3a vt cv cY cY cR caddc co cicc co wcel
      wa vz cR cX vt cv cX cY cX cr wcel cY cr wcel cR crp wcel w3a cX cr wcel
      vt cv cY cY cR caddc co cicc co wcel cX cr wcel cY cr wcel cR crp wcel
      simp1 adantr cX cr wcel cY cr wcel cR crp wcel w3a cY cr wcel vt cv cY
      cY cR caddc co cicc co wcel cX cr wcel cY cr wcel cR crp wcel simp2
      adantr cX cr wcel cY cr wcel cR crp wcel w3a cR crp wcel vt cv cY cY cR
      caddc co cicc co wcel cX cr wcel cY cr wcel cR crp wcel simp3 adantr cX
      cr wcel cY cr wcel cR crp wcel w3a cX cX cX cR caddc co cicc co wcel vt
      cv cY cY cR caddc co cicc co wcel cX cr wcel cY cr wcel cR crp wcel w3a
      cR cX cX cr wcel cY cr wcel cR crp wcel simp1 cX cr wcel cY cr wcel cR
      crp wcel simp3 rmexintlo adantr cX cr wcel cY cr wcel cR crp wcel w3a vt
      cv cY cY cR caddc co cicc co wcel simpr rmrtsqpt ralrimiva syl $.
  rmexside.sub $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R ) )
    /\ ( Im ` z ) e. ( Y [,] ( Y + R ) ) ) } C_ A ) $.
  rmexside1 $p |- ( ph -> A. t e. ( X [,] ( X + R ) ) ( t + ( _i x. Y ) ) e. A
    ) $=
    wph cX cr wcel cY cr wcel cR crp wcel w3a vz cv cre cfv cX cX cR caddc co
      cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab
      cA wss vt cv ci cY cmul co caddc co cA wcel vt cX cX cR caddc co cicc co
      wral wph cX cr wcel cY cr wcel cR crp wcel rmexqedge.1 rmexqedge.2
      rmexqedge.3 3jca rmexside.sub cX cr wcel cY cr wcel cR crp wcel w3a vz
      cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc
      co cicc co wcel wa vz cc crab cA wss wa vt cv ci cY cmul co caddc co cA
      wcel vt cX cX cR caddc co cicc co cX cr wcel cY cr wcel cR crp wcel w3a
      vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab cA wss wa vt cv cX cX cR caddc co
      cicc co wcel wa vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim
      cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA vt cv ci cY cmul co
      caddc co cX cr wcel cY cr wcel cR crp wcel w3a vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab cA wss vt cv cX cX cR caddc co cicc co wcel simplr cX cr wcel cY
      cr wcel cR crp wcel w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz
      cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA wss wa vt cv
      ci cY cmul co caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel vz
      cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel vt cX cX cR
      caddc co cicc co cX cr wcel cY cr wcel cR crp wcel w3a vz cv cre cfv cX
      cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel
      wa vz cc crab cA wss wa vz vt cR cX cY cX cr wcel cY cr wcel cR crp wcel
      w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab cA wss wa cX cr wcel cY cr wcel cR
      crp wcel w3a cX cr wcel cX cr wcel cY cr wcel cR crp wcel w3a vz cv cre
      cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc
      co wcel wa vz cc crab cA wss simpl cX cr wcel cY cr wcel cR crp wcel
      simp1 syl cX cr wcel cY cr wcel cR crp wcel w3a vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab cA wss wa cX cr wcel cY cr wcel cR crp wcel w3a cY cr wcel cX cr
      wcel cY cr wcel cR crp wcel w3a vz cv cre cfv cX cX cR caddc co cicc co
      wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA wss
      simpl cX cr wcel cY cr wcel cR crp wcel simp2 syl cX cr wcel cY cr wcel
      cR crp wcel w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim
      cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA wss wa cX cr wcel cY
      cr wcel cR crp wcel w3a cR crp wcel cX cr wcel cY cr wcel cR crp wcel
      w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab cA wss simpl cX cr wcel cY cr wcel
      cR crp wcel simp3 syl rmexqedge1 r19.21bi sseldd ralrimiva syl2anc $.
  rmexside2 $p |- ( ph -> A. t e. ( X [,] ( X + R ) ) ( t + ( _i x. ( Y + R )
    ) ) e. A ) $=
    wph cX cr wcel cY cr wcel cR crp wcel w3a vz cv cre cfv cX cX cR caddc co
      cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab
      cA wss vt cv ci cY cR caddc co cmul co caddc co cA wcel vt cX cX cR
      caddc co cicc co wral wph cX cr wcel cY cr wcel cR crp wcel rmexqedge.1
      rmexqedge.2 rmexqedge.3 3jca rmexside.sub cX cr wcel cY cr wcel cR crp
      wcel w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY
      cY cR caddc co cicc co wcel wa vz cc crab cA wss wa vt cv ci cY cR caddc
      co cmul co caddc co cA wcel vt cX cX cR caddc co cicc co cX cr wcel cY
      cr wcel cR crp wcel w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz
      cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA wss wa vt cv
      cX cX cR caddc co cicc co wcel wa vz cv cre cfv cX cX cR caddc co cicc
      co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA vt
      cv ci cY cR caddc co cmul co caddc co cX cr wcel cY cr wcel cR crp wcel
      w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab cA wss vt cv cX cX cR caddc co cicc
      co wcel simplr cX cr wcel cY cr wcel cR crp wcel w3a vz cv cre cfv cX cX
      cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa
      vz cc crab cA wss wa vt cv ci cY cR caddc co cmul co caddc co vz cv cre
      cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc
      co wcel wa vz cc crab wcel vt cX cX cR caddc co cicc co cX cr wcel cY cr
      wcel cR crp wcel w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv
      cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA wss wa vz vt cR
      cX cY cX cr wcel cY cr wcel cR crp wcel w3a vz cv cre cfv cX cX cR caddc
      co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc
      crab cA wss wa cX cr wcel cY cr wcel cR crp wcel w3a cX cr wcel cX cr
      wcel cY cr wcel cR crp wcel w3a vz cv cre cfv cX cX cR caddc co cicc co
      wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA wss
      simpl cX cr wcel cY cr wcel cR crp wcel simp1 syl cX cr wcel cY cr wcel
      cR crp wcel w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim
      cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA wss wa cX cr wcel cY
      cr wcel cR crp wcel w3a cY cr wcel cX cr wcel cY cr wcel cR crp wcel w3a
      vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab cA wss simpl cX cr wcel cY cr wcel
      cR crp wcel simp2 syl cX cr wcel cY cr wcel cR crp wcel w3a vz cv cre
      cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc
      co wcel wa vz cc crab cA wss wa cX cr wcel cY cr wcel cR crp wcel w3a cR
      crp wcel cX cr wcel cY cr wcel cR crp wcel w3a vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab cA wss simpl cX cr wcel cY cr wcel cR crp wcel simp3 syl
      rmexqedge2 r19.21bi sseldd ralrimiva syl2anc $.
  rmexside3 $p |- ( ph -> A. t e. ( Y [,] ( Y + R ) ) ( ( X + R ) + ( _i x. t
    ) ) e. A ) $=
    wph cX cr wcel cY cr wcel cR crp wcel w3a vz cv cre cfv cX cX cR caddc co
      cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab
      cA wss cX cR caddc co ci vt cv cmul co caddc co cA wcel vt cY cY cR
      caddc co cicc co wral wph cX cr wcel cY cr wcel cR crp wcel rmexqedge.1
      rmexqedge.2 rmexqedge.3 3jca rmexside.sub cX cr wcel cY cr wcel cR crp
      wcel w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY
      cY cR caddc co cicc co wcel wa vz cc crab cA wss wa cX cR caddc co ci vt
      cv cmul co caddc co cA wcel vt cY cY cR caddc co cicc co cX cr wcel cY
      cr wcel cR crp wcel w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz
      cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA wss wa vt cv
      cY cY cR caddc co cicc co wcel wa vz cv cre cfv cX cX cR caddc co cicc
      co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA cX
      cR caddc co ci vt cv cmul co caddc co cX cr wcel cY cr wcel cR crp wcel
      w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab cA wss vt cv cY cY cR caddc co cicc
      co wcel simplr cX cr wcel cY cr wcel cR crp wcel w3a vz cv cre cfv cX cX
      cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa
      vz cc crab cA wss wa cX cR caddc co ci vt cv cmul co caddc co vz cv cre
      cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc
      co wcel wa vz cc crab wcel vt cY cY cR caddc co cicc co cX cr wcel cY cr
      wcel cR crp wcel w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv
      cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA wss wa vz vt cR
      cX cY cX cr wcel cY cr wcel cR crp wcel w3a vz cv cre cfv cX cX cR caddc
      co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc
      crab cA wss wa cX cr wcel cY cr wcel cR crp wcel w3a cX cr wcel cX cr
      wcel cY cr wcel cR crp wcel w3a vz cv cre cfv cX cX cR caddc co cicc co
      wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA wss
      simpl cX cr wcel cY cr wcel cR crp wcel simp1 syl cX cr wcel cY cr wcel
      cR crp wcel w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim
      cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA wss wa cX cr wcel cY
      cr wcel cR crp wcel w3a cY cr wcel cX cr wcel cY cr wcel cR crp wcel w3a
      vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab cA wss simpl cX cr wcel cY cr wcel
      cR crp wcel simp2 syl cX cr wcel cY cr wcel cR crp wcel w3a vz cv cre
      cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc
      co wcel wa vz cc crab cA wss wa cX cr wcel cY cr wcel cR crp wcel w3a cR
      crp wcel cX cr wcel cY cr wcel cR crp wcel w3a vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab cA wss simpl cX cr wcel cY cr wcel cR crp wcel simp3 syl
      rmexqedge3 r19.21bi sseldd ralrimiva syl2anc $.
  rmexside4 $p |- ( ph -> A. t e. ( Y [,] ( Y + R ) ) ( X + ( _i x. t ) ) e. A
    ) $=
    wph cX cr wcel cY cr wcel cR crp wcel w3a vz cv cre cfv cX cX cR caddc co
      cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab
      cA wss cX ci vt cv cmul co caddc co cA wcel vt cY cY cR caddc co cicc co
      wral wph cX cr wcel cY cr wcel cR crp wcel rmexqedge.1 rmexqedge.2
      rmexqedge.3 3jca rmexside.sub cX cr wcel cY cr wcel cR crp wcel w3a vz
      cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc
      co cicc co wcel wa vz cc crab cA wss wa cX ci vt cv cmul co caddc co cA
      wcel vt cY cY cR caddc co cicc co cX cr wcel cY cr wcel cR crp wcel w3a
      vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab cA wss wa vt cv cY cY cR caddc co
      cicc co wcel wa vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim
      cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA cX ci vt cv cmul co
      caddc co cX cr wcel cY cr wcel cR crp wcel w3a vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab cA wss vt cv cY cY cR caddc co cicc co wcel simplr cX cr wcel cY
      cr wcel cR crp wcel w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz
      cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA wss wa cX ci
      vt cv cmul co caddc co vz cv cre cfv cX cX cR caddc co cicc co wcel vz
      cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel vt cY cY cR
      caddc co cicc co cX cr wcel cY cr wcel cR crp wcel w3a vz cv cre cfv cX
      cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel
      wa vz cc crab cA wss wa vz vt cR cX cY cX cr wcel cY cr wcel cR crp wcel
      w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab cA wss wa cX cr wcel cY cr wcel cR
      crp wcel w3a cX cr wcel cX cr wcel cY cr wcel cR crp wcel w3a vz cv cre
      cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc
      co wcel wa vz cc crab cA wss simpl cX cr wcel cY cr wcel cR crp wcel
      simp1 syl cX cr wcel cY cr wcel cR crp wcel w3a vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab cA wss wa cX cr wcel cY cr wcel cR crp wcel w3a cY cr wcel cX cr
      wcel cY cr wcel cR crp wcel w3a vz cv cre cfv cX cX cR caddc co cicc co
      wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA wss
      simpl cX cr wcel cY cr wcel cR crp wcel simp2 syl cX cr wcel cY cr wcel
      cR crp wcel w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim
      cfv cY cY cR caddc co cicc co wcel wa vz cc crab cA wss wa cX cr wcel cY
      cr wcel cR crp wcel w3a cR crp wcel cX cr wcel cY cr wcel cR crp wcel
      w3a vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab cA wss simpl cX cr wcel cY cr wcel
      cR crp wcel simp3 syl rmexqedge4 r19.21bi sseldd ralrimiva syl2anc $.
$}

${
  $d t z $.
  $d t X $.
  $d t Y $.
  $d t R $.
  $d z X $.
  $d z Y $.
  $d z R $.
  $d t A $.
  $d t F $.
  rmexedge.1 $e |- ( ph -> X e. RR ) $.
  rmexedge.2 $e |- ( ph -> Y e. RR ) $.
  rmexedge.3 $e |- ( ph -> R e. RR+ ) $.
  rmexedge.4 $e |- ( ph -> F e. ( A -cn-> CC ) ) $.
  rmexedge.5 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R ) ) /\
    ( Im ` z ) e. ( Y [,] ( Y + R ) ) ) } C_ A ) $.
  $( Integrability along the bottom edge. $)
  rmexedge1 $p |- ( ph -> ( t e. ( X [,] ( X + R ) ) |-> ( F ` ( t + ( _i x. Y
    ) ) ) ) e. L^1 ) $=
    wph vt cA cR cF cX cY rmexedge.1 rmexedge.2 rmexedge.3 rmexedge.4 wph vz
      vt cA cR cX cY rmexedge.1 rmexedge.2 rmexedge.3 rmexedge.5 rmexside1
      rmexpathh $.
  $( The bottom edge integral is complex. $)
  rmexint1 $p |- ( ph -> S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. Y ) ) ) _d
    t e. CC ) $=
    wph vt cA cR cF cX cY rmexedge.1 rmexedge.2 rmexedge.3 rmexedge.4 wph vz
      vt cA cR cX cY rmexedge.1 rmexedge.2 rmexedge.3 rmexedge.5 rmexside1
      rmexpathih $.
  $( Integrability along the top edge. $)
  rmexedge2 $p |- ( ph -> ( t e. ( X [,] ( X + R ) ) |-> ( F ` ( t + ( _i x. (
    Y + R ) ) ) ) ) e. L^1 ) $=
    wph vt cA cR cF cX cY cR caddc co rmexedge.1 wph cY cR rmexedge.2 wph cR
      rmexedge.3 rpred readdcld rmexedge.3 rmexedge.4 wph vz vt cA cR cX cY
      rmexedge.1 rmexedge.2 rmexedge.3 rmexedge.5 rmexside2 rmexpathh $.
  $( The top edge integral is complex. $)
  rmexint2 $p |- ( ph -> S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. ( Y + R )
    ) ) ) _d t e. CC ) $=
    wph vt cA cR cF cX cY cR caddc co rmexedge.1 wph cY cR rmexedge.2 wph cR
      rmexedge.3 rpred readdcld rmexedge.3 rmexedge.4 wph vz vt cA cR cX cY
      rmexedge.1 rmexedge.2 rmexedge.3 rmexedge.5 rmexside2 rmexpathih $.
  $( Integrability along the right edge. $)
  rmexedge3 $p |- ( ph -> ( t e. ( Y [,] ( Y + R ) ) |-> ( F ` ( ( X + R ) + (
    _i x. t ) ) ) ) e. L^1 ) $=
    wph vt cA cR cF cX cR caddc co cY wph cX cR rmexedge.1 wph cR rmexedge.3
      rpred readdcld rmexedge.2 rmexedge.3 rmexedge.4 wph vz vt cA cR cX cY
      rmexedge.1 rmexedge.2 rmexedge.3 rmexedge.5 rmexside3 rmexpathv $.
  $( The right edge integral is complex. $)
  rmexint3 $p |- ( ph -> S. ( Y [,] ( Y + R ) ) ( F ` ( ( X + R ) + ( _i x. t
    ) ) ) _d t e. CC ) $=
    wph vt cA cR cF cX cR caddc co cY wph cX cR rmexedge.1 wph cR rmexedge.3
      rpred readdcld rmexedge.2 rmexedge.3 rmexedge.4 wph vz vt cA cR cX cY
      rmexedge.1 rmexedge.2 rmexedge.3 rmexedge.5 rmexside3 rmexpathiv $.
  $( Integrability along the left edge. $)
  rmexedge4 $p |- ( ph -> ( t e. ( Y [,] ( Y + R ) ) |-> ( F ` ( X + ( _i x. t
    ) ) ) ) e. L^1 ) $=
    wph vt cA cR cF cX cY rmexedge.1 rmexedge.2 rmexedge.3 rmexedge.4 wph vz
      vt cA cR cX cY rmexedge.1 rmexedge.2 rmexedge.3 rmexedge.5 rmexside4
      rmexpathv $.
  $( The left edge integral is complex. $)
  rmexint4 $p |- ( ph -> S. ( Y [,] ( Y + R ) ) ( F ` ( X + ( _i x. t ) ) ) _d
    t e. CC ) $=
    wph vt cA cR cF cX cY rmexedge.1 rmexedge.2 rmexedge.3 rmexedge.4 wph vz
      vt cA cR cX cY rmexedge.1 rmexedge.2 rmexedge.3 rmexedge.5 rmexside4
      rmexpathiv $.
$}
