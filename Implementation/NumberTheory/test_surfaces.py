# Ravel Project, various models
"""Cross-check the public modular arithmetic operations. See docs/AbelianSurfaces.md."""
from surfaces import *
import unittest

class SurfaceTests(unittest.TestCase):
    def test_factors(self):
        self.assertEqual(expand({2:[-1,2,-2,4]},8),[1,1,None,-1,None,None,None,-1])
        self.assertEqual(expand({2:[0]*4},4),[1,0,None,0])
    def test_new(self):
        for N in [11,14,15,17,19,20,21,24,27,32,37]:
            for form in gp('ravelForm',N,32):
                r=recover(N,form,30)
                self.assertEqual(r['status'],'matched')
                self.assertEqual(elliptic(r['model'],32,True)['coefficients'],form)
    def test_bad(self):
        with self.assertRaises(ValueError):recover(37,[1],4)
        with self.assertRaises(ValueError):recover(11,[1,12,19,4],4)
        with self.assertRaises(ValueError):curve([0,0,0,0,0,1],5)
        with self.assertRaises(ValueError):expand({4:[0,0,0,0]},4)
        self.assertEqual(recover(37,gp('ravelForm',37,12)[0],0)['status'],'search_exhausted')
    def test_reconstruct(self):
        for N in [23,29,31,37,67,73]:
            d=modular_sources(N,47)
            if N==37:d=[modular_curve(N,[0,1],47)]
            hits=[e for e in d if e.get('model',{}).get('status')=='reconstructed']
            self.assertTrue(hits)
            for e in hits:
                self.assertGreater(len(e['model']['geometry']['factors']),6)
        self.assertEqual(modular_curve(43,[1],19)['model']['status'],'no_unique_sextic_relation')
    def test_product(self):
        d=even(0,-1,1,64,True)
        out=reverse_product([d['left']['level'],d['right']['level']],d['coefficients'],4)
        self.assertEqual(len(out['candidates']),1)
        a,b=out['candidates'][0]
        self.assertEqual(split(a['model'],b['model'],64)['coefficients'],d['coefficients'])
    def test_wd(self):
        self.assertEqual(local_wd([[1,0],[0,3]],[[0,1],[0,0]],[])['poly'],['1','-1'])
        self.assertEqual(local_wd([[1,0],[0,3]],[[0,0],[0,0]],[[[-1,0],[0,-1]]])['poly'],[1])
        with self.assertRaises(ValueError):local_wd([[0,1],[1,0]],[[0,1],[0,0]],[])
    def test_ratio(self):
        self.assertEqual(ratio_model([-2,0,1],[0,1],[1],7)['status'],'not_quartic')
        with self.assertRaises(ValueError):ratio_model([-2,0,1],[1],[-2,0,1],7)
        a=ratio_model([-6,0,-1,-7,1],[0,1],[1],43)
        self.assertTrue(a['curve']['two_prime_witness'])
        self.assertEqual(a['curve']['factors'][5],[1,4,5,25])
        self.assertIsNone(a['curve']['coefficients'][1])
if __name__=='__main__':unittest.main()
