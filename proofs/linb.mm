${
  $d k A $.
  $d k B $.
  $d k D $.
  $d k P $.
  $d k X $.
  $d k Y $.
  $d k R $.
  $d k F $.
  $d k T $.
  $d t A $.
  $d t B $.
  $d t D $.
  $d t P $.
  $d t X $.
  $d t Y $.
  $d t R $.
  $d t F $.
  $d t T $.
  $d z A $.
  $d z B $.
  $d z D $.
  $d z P $.
  $d z X $.
  $d z Y $.
  $d z R $.
  $d z F $.
  $d z T $.
  $d j A $.
  $d j B $.
  $d j D $.
  $d j P $.
  $d j X $.
  $d j Y $.
  $d j R $.
  $d j F $.
  $d j T $.
  $d k t z j $.
  $d k ph $.
  $d t ph $.
  $d j ph $.
  rmlinearbound.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmlinearbound.2 $e |- ( ph -> F : A --> CC ) $.
  rmlinearbound.3 $e |- ( ph -> A C_ dom ( CC _D F ) ) $.
  rmlinearbound.4 $e |- ( ph -> P e. A ) $.
  rmlinearbound.5 $e |- ( ph -> T e. RR+ ) $.
  rmlinearbound.6 $e |- ( ph -> X e. RR ) $.
  rmlinearbound.7 $e |- ( ph -> Y e. RR ) $.
  rmlinearbound.8 $e |- ( ph -> R e. RR+ ) $.
  rmlinearbound.9 $e |- ( ph -> { z e. CC | ( ( Re ` z ) e. ( X [,] ( X + R )
    ) /\ ( Im ` z ) e. ( Y [,] ( Y + R ) ) ) } C_ A ) $.
  rmlinearbound.err $e |- ( ( ph /\ j e. { z e. CC | ( ( Re ` z ) e. ( X [,] (
    X + R ) ) /\ ( Im ` z ) e. ( Y [,] ( Y + R ) ) ) } ) -> ( abs ` ( ( F ` j
    ) - ( ( F ` P ) + ( ( ( CC _D F ) ` P ) x. ( j - P ) ) ) ) ) <_ ( ( T / 4
    ) x. R ) ) $.
  $( Subtract the affine approximation, integrate the error, and cancel the
    perimeter factor against one quarter of the prescribed tolerance. $)
  rmlinearbound $p |- ( ph -> ( abs ` ( ( S. ( X [,] ( X + R ) ) ( F ` ( t + (
    _i x. Y ) ) ) _d t - S. ( X [,] ( X + R ) ) ( F ` ( t + ( _i x. ( Y + R )
    ) ) ) _d t ) + ( _i x. ( S. ( Y [,] ( Y + R ) ) ( F ` ( ( X + R ) + ( _i
    x. t ) ) ) _d t - S. ( Y [,] ( Y + R ) ) ( F ` ( X + ( _i x. t ) ) ) _d t
    ) ) ) ) <_ ( T x. ( R ^ 2 ) ) ) $=
    wph vt cX cX cR caddc co cicc co vt cv ci cY cmul co caddc co vk cA vk cv
      cF cfv cP cF cfv cP cc cF cdv co cfv vk cv cP cmin co cmul co caddc co
      cmin co cmpt cfv citg vt cX cX cR caddc co cicc co vt cv ci cY cR caddc
      co cmul co caddc co vk cA vk cv cF cfv cP cF cfv cP cc cF cdv co cfv vk
      cv cP cmin co cmul co caddc co cmin co cmpt cfv citg cmin co ci vt cY cY
      cR caddc co cicc co cX cR caddc co ci vt cv cmul co caddc co vk cA vk cv
      cF cfv cP cF cfv cP cc cF cdv co cfv vk cv cP cmin co cmul co caddc co
      cmin co cmpt cfv citg vt cY cY cR caddc co cicc co cX ci vt cv cmul co
      caddc co vk cA vk cv cF cfv cP cF cfv cP cc cF cdv co cfv vk cv cP cmin
      co cmul co caddc co cmin co cmpt cfv citg cmin co cmul co caddc co cabs
      cfv c4 cR cmul co cT c4 cdiv co cR cmul co cmul co vt cX cX cR caddc co
      cicc co vt cv ci cY cmul co caddc co cF cfv citg vt cX cX cR caddc co
      cicc co vt cv ci cY cR caddc co cmul co caddc co cF cfv citg cmin co ci
      vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv cmul co caddc co cF
      cfv citg vt cY cY cR caddc co cicc co cX ci vt cv cmul co caddc co cF
      cfv citg cmin co cmul co caddc co cabs cfv cT cR c2 cexp co cmul co cle
      wph vz vt cA cR vj vk cA vk cv cF cfv cP cF cfv cP cc cF cdv co cfv vk
      cv cP cmin co cmul co caddc co cmin co cmpt cT c4 cdiv co cR cmul co cX
      cY rmlinearbound.6 rmlinearbound.7 rmlinearbound.8 wph cA cP cF cfv cP
      cc cF cdv co cfv cP vk cF wph cA rmlinearbound.1 rmanopss wph cA cc cP
      cF rmlinearbound.2 rmlinearbound.4 ffvelcdmd wph cA cP cF
      rmlinearbound.1 rmlinearbound.2 rmlinearbound.3 rmlinearbound.4 rmangdc
      wph cA cc cP wph cA rmlinearbound.1 rmanopss rmlinearbound.4 sseldd wph
      cA cc cF rmlinearbound.2 rmlinearbound.3 rmancn rmlinearw
      rmlinearbound.9 wph cT c4 cdiv co cR cmul co wph cT c4 cdiv co cR wph cT
      c4 rmlinearbound.5 c4 crp wcel wph 4rp a1i rpdivcld rmlinearbound.8
      rpmulcld rpred wph vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel vz
      cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel wa vj cv vk
      cA vk cv cF cfv cP cF cfv cP cc cF cdv co cfv vk cv cP cmin co cmul co
      caddc co cmin co cmpt cfv cabs cfv vj cv cF cfv cP cF cfv cP cc cF cdv
      co cfv vj cv cP cmin co cmul co caddc co cmin co cabs cfv cT c4 cdiv co
      cR cmul co cle wph vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel vz
      cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel wa vj cv vk
      cA vk cv cF cfv cP cF cfv cP cc cF cdv co cfv vk cv cP cmin co cmul co
      caddc co cmin co cmpt cfv vj cv cF cfv cP cF cfv cP cc cF cdv co cfv vj
      cv cP cmin co cmul co caddc co cmin co cabs wph vj cv vz cv cre cfv cX
      cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel
      wa vz cc crab wcel wa cA cP cF cfv cP cc cF cdv co cfv cP vk cF vj cv
      wph cA cc wss vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv
      cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel wph cA
      rmlinearbound.1 rmanopss adantr wph cP cF cfv cc wcel vj cv vz cv cre
      cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc
      co wcel wa vz cc crab wcel wph cA cc cP cF rmlinearbound.2
      rmlinearbound.4 ffvelcdmd adantr wph cP cc cF cdv co cfv cc wcel vj cv
      vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab wcel wph cA cP cF rmlinearbound.1
      rmlinearbound.2 rmlinearbound.3 rmlinearbound.4 rmangdc adantr wph cP cc
      wcel vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY
      cY cR caddc co cicc co wcel wa vz cc crab wcel wph cA cc cP wph cA
      rmlinearbound.1 rmanopss rmlinearbound.4 sseldd adantr wph vz cv cre cfv
      cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co
      wcel wa vz cc crab cA vj cv rmlinearbound.9 sselda wph cA cc cF wf vj cv
      vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab wcel rmlinearbound.2 adantr rmlinfvw
      fveq2d rmlinearbound.err eqbrtrd rmexcbound wph vt cX cX cR caddc co
      cicc co vt cv ci cY cmul co caddc co vk cA vk cv cF cfv cP cF cfv cP cc
      cF cdv co cfv vk cv cP cmin co cmul co caddc co cmin co cmpt cfv citg vt
      cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul co caddc co vk cA
      vk cv cF cfv cP cF cfv cP cc cF cdv co cfv vk cv cP cmin co cmul co
      caddc co cmin co cmpt cfv citg cmin co ci vt cY cY cR caddc co cicc co
      cX cR caddc co ci vt cv cmul co caddc co vk cA vk cv cF cfv cP cF cfv cP
      cc cF cdv co cfv vk cv cP cmin co cmul co caddc co cmin co cmpt cfv citg
      vt cY cY cR caddc co cicc co cX ci vt cv cmul co caddc co vk cA vk cv cF
      cfv cP cF cfv cP cc cF cdv co cfv vk cv cP cmin co cmul co caddc co cmin
      co cmpt cfv citg cmin co cmul co caddc co vt cX cX cR caddc co cicc co
      vt cv ci cY cmul co caddc co cF cfv citg vt cX cX cR caddc co cicc co vt
      cv ci cY cR caddc co cmul co caddc co cF cfv citg cmin co ci vt cY cY cR
      caddc co cicc co cX cR caddc co ci vt cv cmul co caddc co cF cfv citg vt
      cY cY cR caddc co cicc co cX ci vt cv cmul co caddc co cF cfv citg cmin
      co cmul co caddc co cabs wph vt cX cX cR caddc co cicc co vt cv ci cY
      cmul co caddc co vk cA vk cv cF cfv cP cF cfv cP cc cF cdv co cfv vk cv
      cP cmin co cmul co caddc co cmin co cmpt cfv citg vt cX cX cR caddc co
      cicc co vt cv ci cY cR caddc co cmul co caddc co vk cA vk cv cF cfv cP
      cF cfv cP cc cF cdv co cfv vk cv cP cmin co cmul co caddc co cmin co
      cmpt cfv citg cmin co ci vt cY cY cR caddc co cicc co cX cR caddc co ci
      vt cv cmul co caddc co vk cA vk cv cF cfv cP cF cfv cP cc cF cdv co cfv
      vk cv cP cmin co cmul co caddc co cmin co cmpt cfv citg vt cY cY cR
      caddc co cicc co cX ci vt cv cmul co caddc co vk cA vk cv cF cfv cP cF
      cfv cP cc cF cdv co cfv vk cv cP cmin co cmul co caddc co cmin co cmpt
      cfv citg cmin co cmul co caddc co vt cX cX cR caddc co cicc co vt cv ci
      cY cmul co caddc co cF cfv citg vt cX cX cR caddc co cicc co vt cv ci cY
      cR caddc co cmul co caddc co cF cfv citg cmin co ci vt cY cY cR caddc co
      cicc co cX cR caddc co ci vt cv cmul co caddc co cF cfv citg vt cY cY cR
      caddc co cicc co cX ci vt cv cmul co caddc co cF cfv citg cmin co cmul
      co caddc co c1 vt cX cX cR caddc co cicc co vt cv ci cY cmul co caddc co
      vk cA cP cF cfv cP cc cF cdv co cfv vk cv cP cmin co cmul co caddc co
      cmpt cfv citg vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul
      co caddc co vk cA cP cF cfv cP cc cF cdv co cfv vk cv cP cmin co cmul co
      caddc co cmpt cfv citg cmin co ci vt cY cY cR caddc co cicc co cX cR
      caddc co ci vt cv cmul co caddc co vk cA cP cF cfv cP cc cF cdv co cfv
      vk cv cP cmin co cmul co caddc co cmpt cfv citg vt cY cY cR caddc co
      cicc co cX ci vt cv cmul co caddc co vk cA cP cF cfv cP cc cF cdv co cfv
      vk cv cP cmin co cmul co caddc co cmpt cfv citg cmin co cmul co caddc co
      cmul co cmin co vt cX cX cR caddc co cicc co vt cv ci cY cmul co caddc
      co cF cfv citg vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul
      co caddc co cF cfv citg cmin co ci vt cY cY cR caddc co cicc co cX cR
      caddc co ci vt cv cmul co caddc co cF cfv citg vt cY cY cR caddc co cicc
      co cX ci vt cv cmul co caddc co cF cfv citg cmin co cmul co caddc co wph
      vz vt cA c1 cR vj cF vk cA cP cF cfv cP cc cF cdv co cfv vk cv cP cmin
      co cmul co caddc co cmpt vk cA vk cv cF cfv cP cF cfv cP cc cF cdv co
      cfv vk cv cP cmin co cmul co caddc co cmin co cmpt cX cY rmlinearbound.6
      rmlinearbound.7 rmlinearbound.8 wph cA cc cF rmlinearbound.2
      rmlinearbound.3 rmancn rmlinearbound.9 wph cA cP cF cfv cP cc cF cdv co
      cfv cP vk wph cA rmlinearbound.1 rmanopss wph cA cc cP cF
      rmlinearbound.2 rmlinearbound.4 ffvelcdmd wph cA cP cF rmlinearbound.1
      rmlinearbound.2 rmlinearbound.3 rmlinearbound.4 rmangdc wph cA cc cP wph
      cA rmlinearbound.1 rmanopss rmlinearbound.4 sseldd rmlinearc wph cA cP
      cF cfv cP cc cF cdv co cfv cP vk cF wph cA rmlinearbound.1 rmanopss wph
      cA cc cP cF rmlinearbound.2 rmlinearbound.4 ffvelcdmd wph cA cP cF
      rmlinearbound.1 rmlinearbound.2 rmlinearbound.3 rmlinearbound.4 rmangdc
      wph cA cc cP wph cA rmlinearbound.1 rmanopss rmlinearbound.4 sseldd wph
      cA cc cF rmlinearbound.2 rmlinearbound.3 rmancn rmlinearw c1 cc wcel wph
      ax1cn a1i wph vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv
      cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel wa vj cv vk cA
      vk cv cF cfv cP cF cfv cP cc cF cdv co cfv vk cv cP cmin co cmul co
      caddc co cmin co cmpt cfv vj cv cF cfv cP cF cfv cP cc cF cdv co cfv vj
      cv cP cmin co cmul co caddc co cmin co vj cv cF cfv c1 vj cv vk cA cP cF
      cfv cP cc cF cdv co cfv vk cv cP cmin co cmul co caddc co cmpt cfv cmul
      co cmin co wph vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv
      cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel wa cA cP cF
      cfv cP cc cF cdv co cfv cP vk cF vj cv wph cA cc wss vj cv vz cv cre cfv
      cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co
      wcel wa vz cc crab wcel wph cA rmlinearbound.1 rmanopss adantr wph cP cF
      cfv cc wcel vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim
      cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel wph cA cc cP cF
      rmlinearbound.2 rmlinearbound.4 ffvelcdmd adantr wph cP cc cF cdv co cfv
      cc wcel vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv
      cY cY cR caddc co cicc co wcel wa vz cc crab wcel wph cA cP cF
      rmlinearbound.1 rmlinearbound.2 rmlinearbound.3 rmlinearbound.4 rmangdc
      adantr wph cP cc wcel vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel
      vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel wph cA
      cc cP wph cA rmlinearbound.1 rmanopss rmlinearbound.4 sseldd adantr wph
      vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab cA vj cv rmlinearbound.9 sselda wph
      cA cc cF wf vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim
      cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel rmlinearbound.2
      adantr rmlinfvw wph vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel
      vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel wa cP cF
      cfv cP cc cF cdv co cfv vj cv cP cmin co cmul co caddc co c1 vj cv vk cA
      cP cF cfv cP cc cF cdv co cfv vk cv cP cmin co cmul co caddc co cmpt cfv
      cmul co vj cv cF cfv cmin wph vj cv vz cv cre cfv cX cX cR caddc co cicc
      co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel
      wa c1 vj cv vk cA cP cF cfv cP cc cF cdv co cfv vk cv cP cmin co cmul co
      caddc co cmpt cfv cmul co cP cF cfv cP cc cF cdv co cfv vj cv cP cmin co
      cmul co caddc co wph vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel
      vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel wa c1 vj
      cv vk cA cP cF cfv cP cc cF cdv co cfv vk cv cP cmin co cmul co caddc co
      cmpt cfv cmul co c1 cP cF cfv cP cc cF cdv co cfv vj cv cP cmin co cmul
      co caddc co cmul co cP cF cfv cP cc cF cdv co cfv vj cv cP cmin co cmul
      co caddc co wph vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv
      cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel wa vj cv vk cA
      cP cF cfv cP cc cF cdv co cfv vk cv cP cmin co cmul co caddc co cmpt cfv
      cP cF cfv cP cc cF cdv co cfv vj cv cP cmin co cmul co caddc co c1 cmul
      wph vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY
      cY cR caddc co cicc co wcel wa vz cc crab wcel wa cA cP cF cfv cP cc cF
      cdv co cfv cP vk vj cv wph cA cc wss vj cv vz cv cre cfv cX cX cR caddc
      co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc
      crab wcel wph cA rmlinearbound.1 rmanopss adantr wph cP cF cfv cc wcel
      vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY
      cR caddc co cicc co wcel wa vz cc crab wcel wph cA cc cP cF
      rmlinearbound.2 rmlinearbound.4 ffvelcdmd adantr wph cP cc cF cdv co cfv
      cc wcel vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv
      cY cY cR caddc co cicc co wcel wa vz cc crab wcel wph cA cP cF
      rmlinearbound.1 rmlinearbound.2 rmlinearbound.3 rmlinearbound.4 rmangdc
      adantr wph cP cc wcel vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel
      vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel wph cA
      cc cP wph cA rmlinearbound.1 rmanopss rmlinearbound.4 sseldd adantr wph
      vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab cA vj cv rmlinearbound.9 sselda
      rmlinfv oveq2d wph vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel vz
      cv cim cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel wa cP cF
      cfv cP cc cF cdv co cfv vj cv cP cmin co cmul co caddc co wph vj cv vz
      cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc
      co cicc co wcel wa vz cc crab wcel wa cP cF cfv cP cc cF cdv co cfv vj
      cv cP cmin co cmul co wph cP cF cfv cc wcel vj cv vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab wcel wph cA cc cP cF rmlinearbound.2 rmlinearbound.4 ffvelcdmd
      adantr wph vj cv vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim
      cfv cY cY cR caddc co cicc co wcel wa vz cc crab wcel wa cP cc cF cdv co
      cfv vj cv cP cmin co wph cP cc cF cdv co cfv cc wcel vj cv vz cv cre cfv
      cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co
      wcel wa vz cc crab wcel wph cA cP cF rmlinearbound.1 rmlinearbound.2
      rmlinearbound.3 rmlinearbound.4 rmangdc adantr wph vj cv vz cv cre cfv
      cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co
      wcel wa vz cc crab wcel wa vj cv cP wph vj cv vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab wcel wa cA cc vj cv wph cA cc wss vj cv vz cv cre cfv cX cX cR
      caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel wa vz
      cc crab wcel wph cA rmlinearbound.1 rmanopss adantr wph vz cv cre cfv cX
      cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR caddc co cicc co wcel
      wa vz cc crab cA vj cv rmlinearbound.9 sselda sseldd wph cP cc wcel vj
      cv vz cv cre cfv cX cX cR caddc co cicc co wcel vz cv cim cfv cY cY cR
      caddc co cicc co wcel wa vz cc crab wcel wph cA cc cP wph cA
      rmlinearbound.1 rmanopss rmlinearbound.4 sseldd adantr subcld mulcld
      addcld mullidd eqtrd eqcomd oveq2d eqtrd rmexcline wph vt cX cX cR caddc
      co cicc co vt cv ci cY cmul co caddc co cF cfv citg vt cX cX cR caddc co
      cicc co vt cv ci cY cR caddc co cmul co caddc co cF cfv citg cmin co ci
      vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv cmul co caddc co cF
      cfv citg vt cY cY cR caddc co cicc co cX ci vt cv cmul co caddc co cF
      cfv citg cmin co cmul co caddc co c1 vt cX cX cR caddc co cicc co vt cv
      ci cY cmul co caddc co vk cA cP cF cfv cP cc cF cdv co cfv vk cv cP cmin
      co cmul co caddc co cmpt cfv citg vt cX cX cR caddc co cicc co vt cv ci
      cY cR caddc co cmul co caddc co vk cA cP cF cfv cP cc cF cdv co cfv vk
      cv cP cmin co cmul co caddc co cmpt cfv citg cmin co ci vt cY cY cR
      caddc co cicc co cX cR caddc co ci vt cv cmul co caddc co vk cA cP cF
      cfv cP cc cF cdv co cfv vk cv cP cmin co cmul co caddc co cmpt cfv citg
      vt cY cY cR caddc co cicc co cX ci vt cv cmul co caddc co vk cA cP cF
      cfv cP cc cF cdv co cfv vk cv cP cmin co cmul co caddc co cmpt cfv citg
      cmin co cmul co caddc co cmul co cmin co vt cX cX cR caddc co cicc co vt
      cv ci cY cmul co caddc co cF cfv citg vt cX cX cR caddc co cicc co vt cv
      ci cY cR caddc co cmul co caddc co cF cfv citg cmin co ci vt cY cY cR
      caddc co cicc co cX cR caddc co ci vt cv cmul co caddc co cF cfv citg vt
      cY cY cR caddc co cicc co cX ci vt cv cmul co caddc co cF cfv citg cmin
      co cmul co caddc co cc0 cmin co vt cX cX cR caddc co cicc co vt cv ci cY
      cmul co caddc co cF cfv citg vt cX cX cR caddc co cicc co vt cv ci cY cR
      caddc co cmul co caddc co cF cfv citg cmin co ci vt cY cY cR caddc co
      cicc co cX cR caddc co ci vt cv cmul co caddc co cF cfv citg vt cY cY cR
      caddc co cicc co cX ci vt cv cmul co caddc co cF cfv citg cmin co cmul
      co caddc co wph c1 vt cX cX cR caddc co cicc co vt cv ci cY cmul co
      caddc co vk cA cP cF cfv cP cc cF cdv co cfv vk cv cP cmin co cmul co
      caddc co cmpt cfv citg vt cX cX cR caddc co cicc co vt cv ci cY cR caddc
      co cmul co caddc co vk cA cP cF cfv cP cc cF cdv co cfv vk cv cP cmin co
      cmul co caddc co cmpt cfv citg cmin co ci vt cY cY cR caddc co cicc co
      cX cR caddc co ci vt cv cmul co caddc co vk cA cP cF cfv cP cc cF cdv co
      cfv vk cv cP cmin co cmul co caddc co cmpt cfv citg vt cY cY cR caddc co
      cicc co cX ci vt cv cmul co caddc co vk cA cP cF cfv cP cc cF cdv co cfv
      vk cv cP cmin co cmul co caddc co cmpt cfv citg cmin co cmul co caddc co
      cmul co cc0 vt cX cX cR caddc co cicc co vt cv ci cY cmul co caddc co cF
      cfv citg vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul co
      caddc co cF cfv citg cmin co ci vt cY cY cR caddc co cicc co cX cR caddc
      co ci vt cv cmul co caddc co cF cfv citg vt cY cY cR caddc co cicc co cX
      ci vt cv cmul co caddc co cF cfv citg cmin co cmul co caddc co cmin wph
      c1 vt cX cX cR caddc co cicc co vt cv ci cY cmul co caddc co vk cA cP cF
      cfv cP cc cF cdv co cfv vk cv cP cmin co cmul co caddc co cmpt cfv citg
      vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul co caddc co vk
      cA cP cF cfv cP cc cF cdv co cfv vk cv cP cmin co cmul co caddc co cmpt
      cfv citg cmin co ci vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv
      cmul co caddc co vk cA cP cF cfv cP cc cF cdv co cfv vk cv cP cmin co
      cmul co caddc co cmpt cfv citg vt cY cY cR caddc co cicc co cX ci vt cv
      cmul co caddc co vk cA cP cF cfv cP cc cF cdv co cfv vk cv cP cmin co
      cmul co caddc co cmpt cfv citg cmin co cmul co caddc co cmul co c1 cc0
      cmul co cc0 wph vt cX cX cR caddc co cicc co vt cv ci cY cmul co caddc
      co vk cA cP cF cfv cP cc cF cdv co cfv vk cv cP cmin co cmul co caddc co
      cmpt cfv citg vt cX cX cR caddc co cicc co vt cv ci cY cR caddc co cmul
      co caddc co vk cA cP cF cfv cP cc cF cdv co cfv vk cv cP cmin co cmul co
      caddc co cmpt cfv citg cmin co ci vt cY cY cR caddc co cicc co cX cR
      caddc co ci vt cv cmul co caddc co vk cA cP cF cfv cP cc cF cdv co cfv
      vk cv cP cmin co cmul co caddc co cmpt cfv citg vt cY cY cR caddc co
      cicc co cX ci vt cv cmul co caddc co vk cA cP cF cfv cP cc cF cdv co cfv
      vk cv cP cmin co cmul co caddc co cmpt cfv citg cmin co cmul co caddc co
      cc0 c1 cmul wph vz vt cA cP cF cfv cP cc cF cdv co cfv cP cR vk cX cY
      wph cA rmlinearbound.1 rmanopss wph cA cc cP cF rmlinearbound.2
      rmlinearbound.4 ffvelcdmd wph cA cP cF rmlinearbound.1 rmlinearbound.2
      rmlinearbound.3 rmlinearbound.4 rmangdc wph cA cc cP wph cA
      rmlinearbound.1 rmanopss rmlinearbound.4 sseldd rmlinearbound.6
      rmlinearbound.7 rmlinearbound.8 rmlinearbound.9 rmlinzero oveq2d wph c1
      c1 cc wcel wph ax1cn a1i mul01d eqtrd oveq2d wph vt cX cX cR caddc co
      cicc co vt cv ci cY cmul co caddc co cF cfv citg vt cX cX cR caddc co
      cicc co vt cv ci cY cR caddc co cmul co caddc co cF cfv citg cmin co ci
      vt cY cY cR caddc co cicc co cX cR caddc co ci vt cv cmul co caddc co cF
      cfv citg vt cY cY cR caddc co cicc co cX ci vt cv cmul co caddc co cF
      cfv citg cmin co cmul co caddc co wph vz vt cA cR cF cX cY
      rmlinearbound.6 rmlinearbound.7 rmlinearbound.8 wph cA cc cF
      rmlinearbound.2 rmlinearbound.3 rmancn rmlinearbound.9 rmblcc subid1d
      eqtrd eqtrd fveq2d wph c4 cR cmul co cT c4 cdiv co cR cmul co cmul co c4
      cT c4 cdiv co cmul co cR cR cmul co cmul co cT cR c2 cexp co cmul co wph
      c4 cR cT c4 cdiv co cR wph c4 c4 crp wcel wph 4rp a1i rpcnd wph cR
      rmlinearbound.8 rpcnd wph cT c4 cdiv co wph cT c4 rmlinearbound.5 c4 crp
      wcel wph 4rp a1i rpdivcld rpcnd wph cR rmlinearbound.8 rpcnd mul4d wph
      c4 cT c4 cdiv co cmul co cT cR cR cmul co cR c2 cexp co cmul wph cT c4
      wph cT rmlinearbound.5 rpcnd wph c4 c4 crp wcel wph 4rp a1i rpcnd wph c4
      c4 crp wcel wph 4rp a1i rpne0d divcan2d wph cR c2 cexp co cR cR cmul co
      wph cR wph cR rmlinearbound.8 rpcnd sqvald eqcomd oveq12d eqtrd 3brtr3d
      $.
$}
