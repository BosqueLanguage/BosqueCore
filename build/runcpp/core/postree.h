#pragma once

#include "../common.h"

#include "bsqtype.h"
#include "integrals.h"

#include "../runtime/allocator/alloc.h"

/*
 * This implementation is based on the algorithm described in "Faster, Simpler Red-Black Trees" 
 * https://ccs.neu.edu/~camoy/pub/red-black-tree.pdf
 */

namespace ᐸRuntimeᐳ
{
    template <int64_t K>
    consteval std::array<XNat, K> create_idx_range() {
        std::array<XNat, K> arr;
        for(int64_t i = 0; i < K; ++i) {
            arr[i] = XNat{i};
        }
        
        return arr;
    }

    template <int64_t K>
    std::array<XNat, K> create_idx_range_from(int64_t start) {
        std::array<XNat, K> arr;
        for(int64_t i = 0; i < K; ++i) {
            arr[i] = XNat{i + start};
        }
        
        return arr;
    }
    
    template<typename T, size_t K>
    class PosRBData
    {
    public:
        RColor color;
        uint16_t bheight; //black height of the subtree rooted at this node

        int32_t dcount; //note that when the color follows immediately in enclosing classes the alignment works
        std::array<T, K> data;

        PosRBData(): color{}, bheight{}, dcount{}, data{} { ; }
        PosRBData(RColor color, uint16_t bheight, const PosRBData<T, K>& data) : color{color}, bheight{bheight}, dcount{data.dcount}, data{data.data} { ; }
        PosRBData(const PosRBData<T, K>& other) = default;

        PosRBData(RColor color, uint16_t bheight, const T& value) : color{color}, bheight{bheight}, dcount{1}, data{value} { ; }
        PosRBData(RColor color, uint16_t bheight, int32_t dcount, const std::array<T, K>& data) : color{color}, bheight{bheight}, dcount{dcount}, data{data} { ; }

        static void zerofill(std::array<T, K>& data, size_t ecount)
        {
            std::fill(data.begin() + ecount, data.end(), T{});
        }

        /** Constructor when we have a range of values  **/
        template<typename Iter>
        PosRBData(RColor color, uint16_t bheight, Iter start, Iter end) : color{color}, bheight{bheight}
        {            
            const size_t size = std::distance(start, end);
            assert(size != 0);
            assert(size <= K);

            std::copy(start, end, this->data.begin());
            this->dcount = size; 
            
            if(size < K) {
                zerofill(this->data, size);
            }
        }

        /** Constructor when we have a single value at position 0 and a range of values that follow -- pushFront style constructor  **/
        template<typename Iter>
        PosRBData(RColor color, uint16_t bheight, const T& ival, Iter rstart, Iter rend) : color{color}, bheight{bheight}
        {   
            const size_t size = 1 + std::distance(rstart, rend);
            assert(size <= K);

            this->data[0] = ival;
            std::copy(rstart, rend, this->data.begin() + 1);
            this->dcount = size;

            if(size < K) {
                zerofill(this->data, size);
            }
        }

        /** Constructor when we have a range of values and a single value at the end -- pushBack style constructor  **/
        template<typename Iter>
        PosRBData(RColor color, uint16_t bheight, Iter lstart, Iter lend, const T& ival) : color{color}, bheight{bheight}
        {          
            const size_t size = std::distance(lstart, lend) + 1;
            assert(size <= K);

            std::copy(lstart, lend, this->data.begin());
            this->data[std::distance(lstart, lend)] = ival;
            this->dcount = size;

            if(size < K) {
                zerofill(this->data, size);
            }
        }

        /** Constructor when we have a range of values, a single value, and then another range of values -- insert middle style constructor  **/
        template<typename Iter>
        PosRBData(RColor color, uint16_t bheight, Iter lstart, Iter lend, const T& ival, Iter rstart, Iter rend) : color{color}, bheight{bheight}
        {
            const size_t size = std::distance(lstart, lend) + 1 + std::distance(rstart, rend);
            assert(size <= K);

            std::copy(lstart, lend, this->data.begin());
            this->data[std::distance(lstart, lend)] = ival;
            std::copy(rstart, rend, this->data.begin() + std::distance(lstart, lend) + 1);
            this->dcount = size;

            if(size < K) {
                zerofill(this->data, size);
            }
        }

        /** Constructor when we have a range of values and then another range of values -- remove middle style constructor  **/
        template<typename Iter>
        PosRBData(RColor color, uint16_t bheight, Iter lstart, Iter lend, Iter rstart, Iter rend) : color{color}, bheight{bheight}
        {
            const size_t size = std::distance(lstart, lend) + std::distance(rstart, rend);
            assert(size <= K);

            std::copy(lstart, lend, this->data.begin());
            std::copy(rstart, rend, this->data.begin() + std::distance(lstart, lend));
            this->dcount = size;

            if(size < K) {
                zerofill(this->data, size);
            }
        }

        PosRBData pushfront(const T& value) const
        {
            assert((size_t)this->dcount < K);
            return PosRBData(this->color, this->bheight, value, this->data.cbegin(), this->data.cbegin() + this->dcount);
        }

        PosRBData pushback(const T& value) const
        {
            assert((size_t)this->dcount < K);
            return PosRBData(this->color, this->bheight, this->data.cbegin(), this->data.cbegin() + this->dcount, value);
        }

        PosRBData insert(int64_t index, const T& value) const
        {
            assert((0 <= index) & (index <= this->dcount));
            assert((size_t)this->dcount < K);

            if(index == 0) {
                return PosRBData(this->color, this->bheight, value, this->data.cbegin(), this->data.cbegin() + this->dcount);
            }
            else if(index == this->dcount) {
                return PosRBData(this->color, this->bheight, this->data.cbegin(), this->data.cbegin() + this->dcount, value);
            }
            else {
                return PosRBData(this->color, this->bheight, this->data.cbegin(), this->data.cbegin() + index, value, this->data.cbegin() + index, this->data.cbegin() + this->dcount);
            }
        }

        PosRBData insertSpillLeft(int64_t index, const T& value, T& spill) const
        {
            assert((0 <= index) & (index <= (int64_t)K));
            assert((size_t)this->dcount == K);
          
            if(index == 0) {
                spill = value;
                return *this;
            }
            else {
                spill = this->data[0];
                return PosRBData(this->color, this->bheight, this->data.cbegin() + 1, this->data.cbegin() + index, value, this->data.cbegin() + index, this->data.cbegin() + this->dcount);
            }
        }

        PosRBData insertSpillRight(int64_t index, const T& value, T& spill) const
        {
            assert((0 <= index) & (index <= (int64_t)K));
            assert((size_t)this->dcount == K);
          
            if(index == K) {
                spill = value;
                return *this;
            }
            else {
                spill = this->data[K - 1];
                return PosRBData(this->color, this->bheight, this->data.cbegin(), this->data.cbegin() + index, value, this->data.cbegin() + index, this->data.cbegin() + (K - 1));
            }
        }

        PosRBData set(int64_t index, const T& value) const
        {
            assert((0 <= index) & (index < this->dcount));
            return PosRBData(this->color, this->bheight, this->data.cbegin(), this->data.cbegin() + index, value, this->data.cbegin() + index + 1, this->data.cbegin() + this->dcount);
        }

        PosRBData delfront() const
        {
            assert(this->dcount > 1);
            return PosRBData(this->color, this->bheight, this->data.cbegin() + 1, this->data.cbegin() + this->dcount);
        }

        PosRBData delback() const
        {
            assert(this->dcount > 1);
            return PosRBData(this->color, this->bheight, this->data.cbegin(), this->data.cbegin() + this->dcount - 1);
        }

        PosRBData delindex(int64_t index) const
        {
            assert((0 <= index) & (index < this->dcount));
            assert(this->dcount > 1);

            if(index == 0) {
                return PosRBData(this->color, this->bheight, this->data.cbegin() + 1, this->data.cbegin() + this->dcount);
            }
            else if(index == this->dcount - 1) {
                return PosRBData(this->color, this->bheight, this->data.cbegin(), this->data.cbegin() + this->dcount - 1);
            }
            else {
                return PosRBData(this->color, this->bheight, this->data.cbegin(), this->data.cbegin() + index, this->data.cbegin() + index + 1, this->data.cbegin() + this->dcount);
            }
        }

        bool contains(const T& v) const
        {
            return std::find_if(std::execution::unseq, this->data.cbegin(), this->data.cbegin() + this->dcount, [&v](const T& x){ return (bool)(x == v); }) != (this->data.cbegin() + this->dcount);
        }

        template<bool SafeSimplePred, typename Pred>
        bool find(Pred p, T& res) const
        {
            typename std::array<T, K>::const_iterator ii;
            if constexpr (SafeSimplePred) {
                ii = std::find_if(std::execution::unseq , this->data.cbegin(), this->data.cbegin() + this->dcount, p);
            }
            else {
                ii = std::find_if(std::execution::seq, this->data.cbegin(), this->data.cbegin() + this->dcount, p);
            }

            if(ii == (this->data.cbegin() + this->dcount)) {
                return false;
            }
            else {
                res = *ii;
                return true;
            }
        }

        template<bool SafeSimplePred, typename Pred>
        bool allOf(Pred p) const
        {
            if constexpr (SafeSimplePred) {
                return std::all_of(std::execution::unseq, this->data.cbegin(), this->data.cbegin() + this->dcount, p);
            }
            else {
                auto ii = std::find_if_not(this->data.cbegin(), this->data.cbegin() + this->dcount, p);
                return ii == (this->data.cbegin() + this->dcount);
            }
        }

        template<bool SafeSimplePred, typename Pred>
        bool someOf(Pred p) const
        {
            if constexpr (SafeSimplePred) {
                return std::any_of(std::execution::unseq, this->data.cbegin(), this->data.cbegin() + this->dcount, p);
            }
            else {
                auto ii = std::find_if(this->data.cbegin(), this->data.cbegin() + this->dcount, p);
                return ii != (this->data.cbegin() + this->dcount);
            }
        }

        template<bool SafeSimplePred, typename Pred>
        bool noneOf(Pred p) const
        {
            if constexpr (SafeSimplePred) {
                return std::none_of(std::execution::unseq, this->data.cbegin(), this->data.cbegin() + this->dcount, p);
            }
            else {
                auto ii = std::find_if(this->data.cbegin(), this->data.cbegin() + this->dcount, p);
                return ii == (this->data.cbegin() + this->dcount);
            }
        }

        template<bool SafeSimpleFn, typename U, typename Fn>
        PosRBData<U, K> map(Fn f) const
        {
            std::array<U, K> result{};
            std::transform(this->data.cbegin(), this->data.cbegin() + this->dcount, result.begin(), f);
            
            return PosRBData<U, K>(this->color, this->bheight, this->dcount, result);
        }

        template<bool SafeSimpleFn, typename U, typename Fn>
        PosRBData<U, K> mapIdx(int64_t sidx, Fn f) const
        {
            std::array<XNat, K> zipidx = create_idx_range_from<K>(sidx);

            std::array<U, K> result{};
            std::transform(this->data.cbegin(), this->data.cbegin() + this->dcount, zipidx.begin(), result.begin(), f);
            
            return PosRBData<U, K>(this->color, this->bheight, this->dcount, result);
        }

        template<bool SafeSimpleFn, typename Cmp>
        T minfun(Cmp cmp) const
        {
            if constexpr (SafeSimpleFn) {
                return *std::min_element(std::execution::unseq, this->data.cbegin(), this->data.cbegin() + this->dcount, cmp);
            }
            else {
                return *std::min_element(std::execution::seq, this->data.cbegin(), this->data.cbegin() + this->dcount, cmp);
            }
        }

        template<bool SafeSimpleFn, typename Cmp>
        T maxfun(Cmp cmp) const
        {
            if constexpr (SafeSimpleFn) {
                return *std::max_element(std::execution::unseq, this->data.cbegin(), this->data.cbegin() + this->dcount, cmp);
            }
            else {
                return *std::max_element(std::execution::seq, this->data.cbegin(), this->data.cbegin() + this->dcount, cmp);
            }
        }

        T sum(T init) const
        {
            return std::accumulate(this->data.cbegin(), this->data.cbegin() + this->dcount, init, [](T a, T b) {
                T::checkOverflowAddition(a, b, "List Sum", 0);
                return a + b;
            });
        }

        PosRBData<T, K> sumprefix(T& csum) const
        {
            std::array<T, K> result{};
            T::checkOverflowAddition(csum, this->data[0], "List Prefix Sum", 0);
            
            result[0] = csum + this->data[0];
            for(size_t i = 1; i < (size_t)this->dcount; ++i) {
                T::checkOverflowAddition(result[i - 1], this->data[i], "List Prefix Sum", 0);
                result[i] = result[i - 1] + this->data[i];
            }

            csum = result[this->dcount - 1];
            return PosRBData<T, K>(this->color, this->bheight, this->dcount, result);
        }

        template<bool SafeSimpleFn, typename Fn>
        T reduce_bin(const T& init, Fn op) const
        {
            return std::accumulate(this->data.cbegin(), this->data.cbegin() + this->dcount, init, op);
        }

        template<bool SafeSimpleFn, typename U, typename Fn>
        U reduce_std(const U& init, Fn op) const
        {
            return std::accumulate(this->data.cbegin(), this->data.cbegin() + this->dcount, init, op);
        }

        template<bool SafeSimpleFn, typename U, typename Fn>
        U reduce_std_reverse(const U& init, Fn op) const
        {
            return std::accumulate(std::reverse_iterator(this->data.cbegin() + this->dcount), std::reverse_iterator(this->data.cbegin()), init, op);
        }

        template<bool SafeSimpleFn, typename E, typename Fn>
        void reduce_envref(E& ev, Fn op) const
        {
            std::for_each(this->data.cbegin(), this->data.cbegin() + this->dcount, [&ev, op](const T& x) { op(ev, x); });
        }

        template<bool SafeSimpleFn, typename E, typename Fn>
        void reduce_envref_reverse(E& ev, Fn op) const
        {
            std::for_each(std::reverse_iterator(this->data.cbegin() + this->dcount), std::reverse_iterator(this->data.cbegin()), [&ev, op](const T& x) { op(ev, x); });
        }

        template<bool SafeSimpleFn, typename E, typename U, typename Fn>
        U reduce_full(E& ev, const U& init, Fn op) const
        {
            return std::accumulate(this->data.cbegin(), this->data.cbegin() + this->dcount, init, [&ev, op](const U& acc, const T& x) { return op(ev, acc, x); });
        }

        template<bool SafeSimpleFn, typename E, typename U, typename Fn>
        U reduce_full_reverse(E& ev, const U& init, Fn op) const
        {
            return std::accumulate(std::reverse_iterator(this->data.cbegin() + this->dcount), std::reverse_iterator(this->data.cbegin()), init, [&ev, op](const U& acc, const T& x) { return op(ev, acc, x); });
        }

        template<bool SafeSimpleFn, typename E, typename U, typename Fn>
        PosRBData<U, K> transduce(E& ev, Fn op) const
        {
            std::array<U, K> result{};
            std::transform(this->data.cbegin(), this->data.cbegin() + this->dcount, result.begin(), [&ev, op](const T& x) { return op(ev, x); });
            
            return PosRBData<U, K>(this->color, this->bheight, this->dcount, result);
        }

        template<bool SafeSimpleFn, typename E, typename U, typename Fn>
        PosRBData<U, K> transduce_reverse(E& ev, Fn op) const
        {
            std::array<U, K> result{};
            
            std::transform(std::reverse_iterator(this->data.cbegin() + this->dcount), std::reverse_iterator(this->data.cbegin()), result.begin(), [&ev, op](const T& x) { return op(ev, x); });
            std::reverse(result.begin(), result.begin() + this->dcount);

            return PosRBData<U, K>(this->color, this->bheight, this->dcount, result);
        }

        template<bool SafeSimpleFn, typename U, typename Fn, typename Op>
        U mapreduce(const U& init, Fn f, Op op) const
        {
            auto ddbegin = this->data.cbegin();
            auto ddend = this->data.cbegin() + this->dcount;

            auto acc = init;
            for(auto it = ddbegin; it != ddend; ++it) {
                acc = op(acc, f(*it));
            }
            return acc;
        }

        template<bool SafeSimpleFn, typename U, typename Fn, typename Op>
        U mapreduceidx(const U& init, int64_t sidx, Fn f, Op op) const
        {
            auto ddbegin = this->data.cbegin();
            auto ddend = this->data.cbegin() + this->dcount;

            auto acc = init;
            int64_t idx = sidx;
            for(auto it = ddbegin; it != ddend; ++it, ++idx) {
                acc = op(acc, f(*it, XNat{idx}));
            }
            return acc;
        }

        template<bool SafeSimpleFn, typename U, typename Fn>
        U combine(const U& init, Fn op) const
        {
            return std::accumulate(this->data.cbegin(), this->data.cbegin() + this->dcount, init, op);
        }
    };

    template<typename T, size_t K> class PosRBTreeLeaf;
    template<typename T, size_t K> class PosRBTreeNode;

    template<typename T, size_t K>
    class PosRBNode
    {
    public:
        const PosRBData<T, K> data;

        PosRBNode() : data{} { ; }
        PosRBNode(const PosRBNode<T, K>& other) = default;

        PosRBNode(const PosRBData<T, K>& data) : data{data} { ; }
        PosRBNode(RColor color, uint16_t bheight, const PosRBData<T, K>& data) : data{color, bheight, data} { ; }
    };

    template<typename T, size_t K>
    class PosRBTreeLeaf : public PosRBNode<T, K>
    {
    public:
        PosRBTreeLeaf() : PosRBNode<T, K>{} { ; }
        PosRBTreeLeaf(const PosRBTreeLeaf& other) = default;

        PosRBTreeLeaf(const PosRBData<T, K>& data) : PosRBNode<T, K>{data} { ; }
        PosRBTreeLeaf(RColor color, uint16_t bheight, const PosRBData<T, K>& data) : PosRBNode<T, K>{color, bheight, data} { ; }
    };
    
    template<typename T, int64_t K>
    consteval TypeInfo g_typeinfo_PosRBTreeLeaf_generate(uint32_t tid, const char* mask, const char* tname, bool quickrelease)
    {
        return TypeInfo{
            tid,
            sizeof(PosRBTreeLeaf<T, K>),
            byteSizeToSlotCount(sizeof(PosRBTreeLeaf<T, K>)),
            LayoutTag::Ref,
            mask,
            nullptr,
            0,
            nullptr,
            0,
            TypeOpDispatchInfo{},
            tname,
            quickrelease
        };
    }

    template<typename T, size_t K> 
    class PosRBTreeNode : public PosRBNode<T, K>
    {
    public:
        const PosRBNode<T, K>* left;
        const PosRBNode<T, K>* right;
        int64_t tcount; //total number of elements in the subtree rooted at this node

        PosRBTreeNode() : PosRBNode<T, K>{}, left{}, right{}, tcount{} { ; }
        PosRBTreeNode(const PosRBTreeNode& other) = default;

        PosRBTreeNode(RColor color, uint16_t bheight, int64_t tcount, const PosRBNode<T, K>* left, const PosRBNode<T, K>* right, const PosRBData<T, K>& data) : PosRBNode<T, K>{color, bheight, data}, left{left}, right{right}, tcount{tcount} { ; }
    };

    template<typename T, size_t K> 
    consteval TypeInfo g_typeinfo_PosRBTreeNode_generate(uint32_t tid, const char* mask, const char* tname)
    {
        return TypeInfo{
            tid,
            sizeof(PosRBTreeNode<T, K>),
            byteSizeToSlotCount(sizeof(PosRBTreeNode<T, K>)),
            LayoutTag::Ref,
            mask,
            nullptr,
            0,
            nullptr,
            0,
            TypeOpDispatchInfo{},
            tname,
            false
        };
    }

    template<typename T, size_t K, uint32_t TreeID>
    class PosRBTree
    {
    public:
        PosRBNode<T, K>* root;

        static const TypeInfo* s_leaftypeinfo;
        thread_local static GCAllocator<PosRBTreeLeaf<T, K>>* s_leafallocator;

        static const TypeInfo* s_nodetypeinfo;
        thread_local static GCAllocator<PosRBTreeNode<T, K>>* s_nodeallocator;

        PosRBTree() : root{} { ; }
        PosRBTree(PosRBNode<T, K>* node) : root{node} { ; }
        PosRBTree(const PosRBTree& other) = default;

        static bool isLeafType(const PosRBNode<T, K>* node) { return (node != nullptr) && (gcGetTypeInfo(const_cast<PosRBNode<T, K>*>(node)) == s_leaftypeinfo); }
        static bool isNodeType(const PosRBNode<T, K>* node) { return (node != nullptr) && (gcGetTypeInfo(const_cast<PosRBNode<T, K>*>(node)) == s_nodetypeinfo); }

        static const PosRBTreeLeaf<T, K>* asLeafType(const PosRBNode<T, K>* node) { return static_cast<const PosRBTreeLeaf<T, K>*>(node); }
        static const PosRBTreeNode<T, K>* asNodeType(const PosRBNode<T, K>* node) { return static_cast<const PosRBTreeNode<T, K>*>(node); }

        static int64_t reprGetBHeight(const PosRBNode<T, K>* node)
        {
            return (node != nullptr) ? node->data.bheight : 1;
        }

        static int64_t reprGetCount(const PosRBNode<T, K>* node)
        {
            if(node == nullptr) {
                return 0;
            }
            else {
                return (isLeafType(node)) ? node->data.dcount : asNodeType(node)->tcount;
            }
        }

        static const PosRBNode<T, K>* reprGetLeft(const PosRBNode<T, K>* node) 
        {
            return (isNodeType(node)) ? asNodeType(node)->left : nullptr;
        }

        static const PosRBNode<T, K>* reprGetRight(const PosRBNode<T, K>* node) 
        {
            return (isNodeType(node)) ? asNodeType(node)->right : nullptr;
        }

        static uint16_t computeNewBHeight_ForTreeLeaf(RColor color) { return 1 + ((color == RColor::Black) ? 1 : 0); }
        static uint16_t computeNewBHeight_ForTreeNode(RColor color, const PosRBNode<T, K>* left, const PosRBNode<T, K>* right) { return reprGetBHeight(left) + ((color == RColor::Black) ? 1 : 0); }
        static int64_t computeNewCount_ForTreeNode(const PosRBNode<T, K>* left, const PosRBNode<T, K>* right, const PosRBData<T, K>& data) { return reprGetCount(left) + reprGetCount(right) + data.dcount; }

        template <typename Iter>
        static PosRBNode<T, K>* mkinitial(Iter start, Iter end)
        {
            return s_leafallocator->construct(PosRBData<T, K>(RColor::Black, 2, start, end));
        }

        template <typename Iter>
        static PosRBNode<T, K>* mkinitial_red(Iter start, Iter end)
        {
            return s_leafallocator->construct(PosRBData<T, K>(RColor::Red, 1, start, end));
        }

        template <typename Iter>
        static PosRBNode<T, K>* mkinitial(const T& value, Iter start, Iter end)
        {
            return s_leafallocator->construct(PosRBData<T, K>(RColor::Black, 2, value, start, end));
        }

        template <typename Iter>
        static PosRBNode<T, K>* mkinitial(Iter start, Iter end, const T& value)
        {
            return s_leafallocator->construct(PosRBData<T, K>(RColor::Black, 2, start, end, value));
        }

        template <typename Iter>
        static PosRBNode<T, K>* mkinitial(Iter lstart, Iter lend, const T& value, Iter rstart, Iter rend)
        {
            return s_leafallocator->construct(PosRBData<T, K>(RColor::Black, 2, lstart, lend, value, rstart, rend));
        }

        template <typename Iter>
        static PosRBNode<T, K>* mkinitial_append(Iter lstart, Iter lend, Iter rstart, Iter rend)
        {
            return s_leafallocator->construct(PosRBData<T, K>(RColor::Black, 2, lstart, lend, rstart, rend));
        }

        static PosRBNode<T, K>* mknode(RColor color, const PosRBNode<T, K>* left, const PosRBNode<T, K>* right, const PosRBData<T, K>& data)
        {
            if(left == nullptr && right == nullptr) {
                return s_leafallocator->construct(color, computeNewBHeight_ForTreeLeaf(color), data);
            }
            else {
                return s_nodeallocator->construct(color, computeNewBHeight_ForTreeNode(color, left, right), computeNewCount_ForTreeNode(left, right, data), left, right, data);
            }
        }

        static PosRBNode<T, K>* copyNodeReplaceData(const PosRBNode<T, K>* node, const PosRBData<T, K>& ndata)
        {
            if(isLeafType(node)) {
                return s_leafallocator->construct(node->data.color, computeNewBHeight_ForTreeLeaf(node->data.color), ndata);
            }  
            else {
                const PosRBTreeNode<T, K>* tnode = asNodeType(node);
                return s_nodeallocator->construct(node->data.color, computeNewBHeight_ForTreeNode(node->data.color, tnode->left, tnode->right), computeNewCount_ForTreeNode(tnode->left, tnode->right, ndata), tnode->left, tnode->right, ndata);
            }
        }

        static PosRBNode<T, K>* mkcopynode(RColor color, const PosRBNode<T, K>* left, const PosRBNode<T, K>* right, const PosRBData<T, K>& data)
        {
            if(left == nullptr && right == nullptr) {
                return s_leafallocator->construct(color, computeNewBHeight_ForTreeLeaf(color), data);
            }
            else {
                return s_nodeallocator->construct(color, computeNewBHeight_ForTreeNode(color, left, right), computeNewCount_ForTreeNode(left, right, data), left, right, data);
            }
        }

        static const PosRBNode<T, K>* reprGetMinNode(const PosRBNode<T, K>* curr)
        {
            while(reprGetLeft(curr) != nullptr) {
                curr = reprGetLeft(curr);
            }
            return curr;
        }

        static const PosRBNode<T, K>* reprGetMaxNode(const PosRBNode<T, K>* curr)
        {
            while(reprGetRight(curr) != nullptr) {
                curr = reprGetRight(curr);
            }
            return curr;
        }

        static const PosRBNode<T, K>* reprGetIndexNode(int64_t index, const PosRBNode<T, K>* curr)
        {
            while(true) {
                const PosRBNode<T, K>* l = reprGetLeft(curr);
                int64_t lcount = reprGetCount(l);

                if(index < lcount) {
                    curr = l;
                }
                else if(index >= lcount + curr->data.dcount) {
                    index -= (lcount + curr->data.dcount);
                    curr = reprGetRight(curr);
                }
                else {
                    return curr; //index is within the current node
                }
            }
        }

        static T reprGetIndexValue(int64_t index, const PosRBNode<T, K>* curr)
        {
            while(true) {
                const PosRBNode<T, K>* l = reprGetLeft(curr);
                int64_t lcount = reprGetCount(l);

                if(index < lcount) {
                    curr = l;
                }
                else if(index >= lcount + curr->data.dcount) {
                    index -= (lcount + curr->data.dcount);
                    curr = reprGetRight(curr);
                }
                else {
                    return curr->data.data[index - lcount]; //index is within the current node
                }
            }
        }

private:
        enum class InsertResultTag
        {
            Done,
            Tree
        };

        class InsertResult
        {
        public:
            const InsertResultTag tag;
            const PosRBNode<T, K>* tnode;

            static InsertResult makeDone(const PosRBNode<T, K>* tnode) { return InsertResult{InsertResultTag::Done, tnode}; }
            static InsertResult makeTree(const PosRBNode<T, K>* ptree) { return InsertResult{InsertResultTag::Tree, ptree}; }

            bool isEmpty() const { return this->tnode == nullptr; }
            bool isDone() const { return this->tag == InsertResultTag::Done; }
            bool isTree() const { return this->tag == InsertResultTag::Tree; }

            template<typename Fn>
            InsertResult apply(Fn fn) const
            {
                return InsertResult{this->tag, fn(this->tnode)};
            }
        };
        constexpr static InsertResult emptyInsertResult{InsertResultTag::Done, nullptr};

        enum class DeleteResultTag
        {
            Done,
            Short
        };

        class DeleteResult
        {
        public:
            const DeleteResultTag tag;
            const PosRBNode<T, K>* tnode;

            static DeleteResult makeDone(const PosRBNode<T, K>* tnode) { return DeleteResult{DeleteResultTag::Done, tnode}; }
            static DeleteResult makeShort(const PosRBNode<T, K>* tnode) { return DeleteResult{DeleteResultTag::Short, tnode}; }

            bool isEmpty() const { return this->tnode == nullptr; }
            bool isDone() const { return this->tag == DeleteResultTag::Done; }
            bool isShort() const { return this->tag == DeleteResultTag::Short; }

            template<typename Fn>
            DeleteResult apply(Fn fn) const
            {
                return DeleteResult{this->tag, fn(this->tnode)};
            }
        };
        constexpr static DeleteResult emptyDeleteResult{DeleteResultTag::Done, nullptr};

        static int64_t checkRBPathLengthInvariant(const PosRBNode<T, K>* node)
        {
            if(node == nullptr) {
                return 0;
            }
            
            if(isLeafType(node)) {
                return (node->data.color == RColor::Black) ? 1 : 0;
            }
            else {
                const PosRBTreeNode<T, K>* tnode = asNodeType(node);
            
                int64_t lc = checkRBPathLengthInvariant(tnode->left);
                if(lc == -1) {
                    return -1;
                }

                int64_t rc = checkRBPathLengthInvariant(tnode->right);
                if(rc == -1) {
                    return -1;
                }

                if(lc != rc) { // black height mismatch
                    return -1;
                }

                return (node->data.color == RColor::Black) ? (lc + 1) : lc;
            }
        }

        static bool checkRBChildColorInvariant(const PosRBNode<T, K>* node)
        {
            if(node == nullptr || isLeafType(node)) {
                return true;
            } 
            else {
                const PosRBTreeNode<T, K>* tnode = asNodeType(node);
                
                if(tnode->data.color == RColor::Red) {
                    if(tnode->left != nullptr && tnode->left->data.color == RColor::Red) {
                        return false;
                    }
                    if(tnode->right != nullptr && tnode->right->data.color == RColor::Red) {
                        return false;
                    }
                }

                return checkRBChildColorInvariant(tnode->left) && checkRBChildColorInvariant(tnode->right);
            }

            return true;
        }

        static bool checkRBLeafInvariant(const PosRBNode<T, K>* node)
        {
            if(node == nullptr || isLeafType(node)) {
                return true;
            }
            else {
                const PosRBTreeNode<T, K>* tnode = asNodeType(node);
                
                if(tnode->left == nullptr && tnode->right == nullptr) {
                    return false;
                }

                return checkRBLeafInvariant(tnode->left) && checkRBLeafInvariant(tnode->right);
            }
        }

        static bool checkRBInvariants(const PosRBNode<T, K>* node)
        {
            return checkRBChildColorInvariant(node) && checkRBPathLengthInvariant(node) >= 0 && checkRBLeafInvariant(node);
        }
            
        static void debugAssertInvariants(const PosRBNode<T, K>* node, int64_t expectedCount)
        {
            assert(checkRBInvariants(node));
            assert(reprGetCount(node) == expectedCount);
        }

        // double red violation on the LL side  (B (R (R a x b) y c) z d) = T (R (B a x b) y (B c z d))
        static InsertResult insbalancehelper_RR_LL(const PosRBNode<T, K>* cur)
        {
            assert(cur != nullptr);

            if(cur->data.color != RColor::Black) {
                return emptyInsertResult;
            }

            if(isLeafType(cur)) {
                return emptyInsertResult;
            }
            else {
                const PosRBTreeNode<T, K>* tnode = asNodeType(cur);

                const PosRBNode<T, K>* l = reprGetLeft(tnode);
                if(l == nullptr || l->data.color != RColor::Red) {
                    return emptyInsertResult;
                }

                const PosRBNode<T, K>* ll = reprGetLeft(l);
                if(ll == nullptr || ll->data.color != RColor::Red) {
                    return emptyInsertResult;
                }

                return InsertResult::makeTree(
                    mknode(RColor::Red, 
                        mkcopynode(RColor::Black, reprGetLeft(ll), reprGetRight(ll), ll->data), 
                        mkcopynode(RColor::Black, reprGetRight(l), reprGetRight(tnode), tnode->data),
                        l->data
                    )
                );
            }
        }

        // double red violation on the LR side  (B (R a x (R b y c)) z d) = T (R (B a x b) y (B c z d))
        static InsertResult insbalancehelper_RR_LR(const PosRBNode<T, K>* cur)
        {
            assert(cur != nullptr);

            if(cur->data.color != RColor::Black) {
                return emptyInsertResult;
            }

            if(isLeafType(cur)) {
                return emptyInsertResult;
            }
            else {
                const PosRBTreeNode<T, K>* tnode = asNodeType(cur);

                const PosRBNode<T, K>* l  = reprGetLeft(tnode);
                if(l == nullptr || l->data.color != RColor::Red) {
                    return emptyInsertResult;
                }

                const PosRBNode<T, K>* lr = reprGetRight(l);
                if(lr == nullptr || lr->data.color != RColor::Red) {
                    return emptyInsertResult;
                }

                return InsertResult::makeTree(
                    mknode(RColor::Red, 
                        mkcopynode(RColor::Black, reprGetLeft(l), reprGetLeft(lr), l->data), 
                        mkcopynode(RColor::Black, reprGetRight(lr), reprGetRight(tnode), tnode->data),
                        lr->data
                    )
                );
            }
        }

        // double red violation on the RL side  (B a x (R (R b y c) z d)) = T (R (B a x b) y (B c z d))
        static InsertResult insbalancehelper_RR_RL(const PosRBNode<T, K>* cur)
        {
            assert(cur != nullptr);
            
            if(cur->data.color != RColor::Black) {
                return emptyInsertResult;
            }

            if(isLeafType(cur)) {
                return emptyInsertResult;
            }
            else {
                const PosRBTreeNode<T, K>* tnode = asNodeType(cur);

                const PosRBNode<T, K>* r = reprGetRight(tnode);
                if(r == nullptr || r->data.color != RColor::Red) {
                    return emptyInsertResult;
                }

                const PosRBNode<T, K>* rl = reprGetLeft(r);
                if(rl == nullptr || rl->data.color != RColor::Red) {
                    return emptyInsertResult;
                }

                return InsertResult::makeTree(
                    mknode(RColor::Red, 
                        mkcopynode(RColor::Black, reprGetLeft(tnode), reprGetLeft(rl), tnode->data), 
                        mkcopynode(RColor::Black, reprGetRight(rl), reprGetRight(r), r->data),
                        rl->data
                    )
                );
            }
        }

        // double red violation on the RR side balance (B a x (R b y (R c z d))) = T (R (B a x b) y (B c z d))
        static InsertResult insbalancehelper_RR_RR(const PosRBNode<T, K>* cur)
        {
            assert(cur != nullptr);

            if(cur->data.color != RColor::Black) {
                return emptyInsertResult;
            }

            if(isLeafType(cur)) {
                return emptyInsertResult;
            }
            else {
                const PosRBTreeNode<T, K>* tnode = asNodeType(cur);

                const PosRBNode<T, K>* r = reprGetRight(tnode);
                if(r == nullptr || r->data.color != RColor::Red) {
                    return emptyInsertResult;
                }

                const PosRBNode<T, K>* rr = reprGetRight(r);
                if(rr == nullptr || rr->data.color != RColor::Red) {
                    return emptyInsertResult;
                }

                return InsertResult::makeTree(
                    mknode(RColor::Red, 
                        mkcopynode(RColor::Black, reprGetLeft(tnode), reprGetLeft(r), tnode->data), 
                        mkcopynode(RColor::Black, reprGetLeft(rr), reprGetRight(rr), rr->data),
                        r->data
                    )
                );
            }
        }

        // Just roll up the black nodes -- balance (B a x b) = D (B a x b)
        static InsertResult insbalancehelper_S_B(const PosRBNode<T, K>* cur)
        {
            assert(cur != nullptr);

            if(cur->data.color != RColor::Black) {
                return emptyInsertResult;
            }

            return InsertResult::makeDone(cur);
        }

        // Tentatively roll up the red nodes -- balance (R a x b) = T (R a x b)
        static InsertResult insbalancehelper_S_R(const PosRBNode<T, K>* cur)
        {
            assert(cur != nullptr);

            if(cur->data.color != RColor::Red) {
                return emptyInsertResult;
            }

            return InsertResult::makeTree(cur);
        }

        static InsertResult insbalance(const InsertResult& rres)
        {
            if(rres.isDone()) {
                return rres;
            }

            const PosRBNode<T, K>* cur = rres.tnode;

            InsertResult res_rr_ll = insbalancehelper_RR_LL(cur);
            if(!res_rr_ll.isEmpty()) {
                return res_rr_ll;
            }

            InsertResult res_rr_lr = insbalancehelper_RR_LR(cur);
            if(!res_rr_lr.isEmpty()) {
                return res_rr_lr;
            }

            InsertResult res_rr_rl = insbalancehelper_RR_RL(cur);
            if(!res_rr_rl.isEmpty()) {
                return res_rr_rl;
            }
            
            InsertResult res_rr_rr = insbalancehelper_RR_RR(cur);
            if(!res_rr_rr.isEmpty()) {
                return res_rr_rr;
            }

            InsertResult res_s_b = insbalancehelper_S_B(cur);
            if(!res_s_b.isEmpty()) {
                return res_s_b;
            }

            return insbalancehelper_S_R(cur);
        }

        static InsertResult pushfrontrec(const PosRBNode<T, K>* curr, const T& value)
        {
            //add the element in a new leaf
            if(curr == nullptr) {
                PosRBTreeLeaf<T, K>* nleaf = s_leafallocator->construct(PosRBData<T, K>(RColor::Red, 1, value));
                return InsertResult::makeTree(nleaf);
            }

            //we can add the element without modifying structure -- no rebalancing needed just copy spine
            if((size_t)curr->data.dcount < K && reprGetLeft(curr) == nullptr) {
                PosRBNode<T, K>* nnode = copyNodeReplaceData(curr, curr->data.pushfront(value));
                return InsertResult::makeDone(nnode);
            }
            else {
                InsertResult nleft = pushfrontrec(reprGetLeft(curr), value);
                return insbalance(nleft.apply([curr](const PosRBNode<T, K>* tnode) { return mknode(curr->data.color, tnode, reprGetRight(curr), curr->data); }));
            }
        }

        static InsertResult pushbackrec(const PosRBNode<T, K>* curr, const T& value)
        {
            //add the element in a new leaf
            if(curr == nullptr) {
                PosRBTreeLeaf<T, K>* nleaf = s_leafallocator->construct(PosRBData<T, K>(RColor::Red, 1, value));
                return InsertResult::makeTree(nleaf);
            }

            //we can add the element without modifying structure -- no rebalancing needed just copy spine
            if((size_t)curr->data.dcount < K && reprGetRight(curr) == nullptr) {
                PosRBNode<T, K>* nnode = copyNodeReplaceData(curr, curr->data.pushback(value));
                return InsertResult::makeDone(nnode);
            }
            else {
                InsertResult nright = pushbackrec(reprGetRight(curr), value);
                return insbalance(nright.apply([curr](const PosRBNode<T, K>* tnode) { return mknode(curr->data.color, reprGetLeft(curr), tnode, curr->data); }));
            }
        }

        static InsertResult insertrec(const PosRBNode<T, K>* curr, int64_t index, const T& value)
        {
            if(curr == nullptr) {
                //add the element in a new leaf
                PosRBTreeLeaf<T, K>* nleaf = s_leafallocator->construct(PosRBData<T, K>(RColor::Red, 1, value));
                return InsertResult::makeTree(nleaf);
            }

            if(isLeafType(curr)) {
                const PosRBTreeLeaf<T, K>* leaf = asLeafType(curr);
                
                if((size_t)curr->data.dcount < K) {
                    PosRBNode<T, K>* nnode = copyNodeReplaceData(curr, curr->data.insert(index, value));
                    return InsertResult::makeDone(nnode);
                }
                else {
                    if(index < (int64_t)K / 2) {
                        //then spill the insert element down to the left
                        T spill;
                        PosRBData<T, K> ndata = curr->data.insertSpillLeft(index, value, spill);
                        PosRBTreeLeaf<T, K>* lleaf = s_leafallocator->construct(PosRBData<T, K>(RColor::Red, 1, spill));
                        return insbalance(InsertResult::makeTree(mknode(ndata.color, lleaf, nullptr, ndata)));
                    }
                    else {
                        //then spill the insert element down to the right
                        T spill;
                        PosRBData<T, K> ndata = curr->data.insertSpillRight(index, value, spill);
                        PosRBTreeLeaf<T, K>* rleaf = s_leafallocator->construct(PosRBData<T, K>(RColor::Red, 1, spill));
                        return insbalance(InsertResult::makeTree(mknode(ndata.color, nullptr, rleaf, ndata)));
                    }
                }
            }
            else {
                const PosRBTreeNode<T, K>* opnode = asNodeType(curr);
                const PosRBNode<T, K>* l = opnode->left;
                const PosRBNode<T, K>* r = opnode->right;
                
                int64_t lcount = reprGetCount(l);
                if(index < lcount) {
                    //insert to left
                    if(index == lcount && (size_t)curr->data.dcount < K) {
                        //we can add the element without modifying structure -- no rebalancing needed just copy spine
                        PosRBNode<T, K>* nnode = copyNodeReplaceData(curr, curr->data.pushfront(value));
                        return InsertResult::makeDone(nnode);
                    }
                    else {
                        InsertResult nleft = insertrec(l, index, value);
                        return insbalance(nleft.apply([opnode, r](const PosRBNode<T, K>* tnode) { return mknode(opnode->data.color, tnode, r, opnode->data); }));
                    }
                }
                else if(index >= lcount + opnode->data.dcount) {
                    //insert to right
                    if(index == lcount + opnode->data.dcount && (size_t)opnode->data.dcount < K) {
                        //we can add the element without modifying structure -- no rebalancing needed just copy spine
                        PosRBNode<T, K>* nnode = copyNodeReplaceData(curr, curr->data.pushback(value));
                        return InsertResult::makeDone(nnode);
                    }
                    else {
                        InsertResult nright = insertrec(r, index - (lcount + opnode->data.dcount), value);
                        return insbalance(nright.apply([opnode, l](const PosRBNode<T, K>* tnode) { return mknode(opnode->data.color, l, tnode, opnode->data); }));
                    }
                }
                else {
                    int64_t nidx = index - lcount;

                    if((size_t)curr->data.dcount < K) {
                        //we can add the element without modifying structure -- no rebalancing needed just copy spine
                        PosRBNode<T, K>* nnode = copyNodeReplaceData(curr, curr->data.insert(nidx, value));
                        return InsertResult::makeDone(nnode);
                    }
                    else {
                        bool leftspill = (l == nullptr) || (r != nullptr && nidx < (int64_t)K / 2);

                        if(leftspill) {
                            //then spill the insert element down to the left
                            T spill;
                            PosRBData<T, K> ndata = curr->data.insertSpillLeft(nidx, value, spill);
                            InsertResult nleft = pushbackrec(l, spill);
                            return insbalance(nleft.apply([opnode, r, &ndata](const PosRBNode<T, K>* tnode) { return mknode(ndata.color, tnode, r, ndata); }));
                        }
                        else {
                            //then spill the insert element down to the right
                            T spill;
                            PosRBData<T, K> ndata = curr->data.insertSpillRight(nidx, value, spill);
                            InsertResult nright = pushfrontrec(r, spill);
                            return insbalance(nright.apply([opnode, l, &ndata](const PosRBNode<T, K>* tnode) { return mknode(ndata.color, l, tnode, ndata); }));
                        }
                    }
                }
            }
        }

        static InsertResult pushfrontrec(const PosRBNode<T, K>* curr, const PosRBData<T, K>& leafdata)
        {
            //add the element in a new leaf
            if(curr == nullptr) {
                return InsertResult::makeTree(s_leafallocator->construct(leafdata));
            }
            else {
                InsertResult nleft = pushfrontrec(reprGetLeft(curr), leafdata);
                return insbalance(nleft.apply([curr](const PosRBNode<T, K>* tnode) { return mknode(curr->data.color, tnode, reprGetRight(curr), curr->data); }));
            }
        }

        static InsertResult pushbackrec(const PosRBNode<T, K>* curr, const PosRBData<T, K>& leafdata)
        {
            //add the element in a new leaf
            if(curr == nullptr) {
                return InsertResult::makeTree(s_leafallocator->construct(leafdata));
            }
            else {
                InsertResult nright = pushbackrec(reprGetRight(curr), leafdata);
                return insbalance(nright.apply([curr](const PosRBNode<T, K>* tnode) { return mknode(curr->data.color, reprGetLeft(curr), tnode, curr->data); }));
            }
        }

        static InsertResult joinleftrec(const PosRBNode<T, K>* curr, const PosRBNode<T, K>* insnode, const PosRBData<T, K>& kdata, int64_t insbheight)
        {
            //produce tree of shape (insnode kdata curr)
            assert(insbheight <= reprGetBHeight(curr));

            if(insbheight == reprGetBHeight(curr)) {
                return InsertResult::makeTree(mknode(RColor::Red, insnode, curr, kdata));
            }
            else {
                InsertResult nleft = joinleftrec(reprGetLeft(curr), insnode, kdata, insbheight);
                return insbalance(nleft.apply([curr](const PosRBNode<T, K>* tnode) { return mknode(curr->data.color, tnode, reprGetRight(curr), curr->data); }));
            }
        }

        static InsertResult joinrightrec(const PosRBNode<T, K>* curr, const PosRBNode<T, K>* insnode, const PosRBData<T, K>& kdata, int64_t insbheight)
        {
            //produce tree of shape (curr kdata insnode)
            assert(reprGetBHeight(insnode) <= reprGetBHeight(curr));

            if(reprGetBHeight(insnode) == reprGetBHeight(curr)) {
                return InsertResult::makeTree(mknode(RColor::Red, curr, insnode, kdata));
            }
            else {
                InsertResult nright = joinrightrec(reprGetRight(curr), insnode, kdata, insbheight);
                return insbalance(nright.apply([curr](const PosRBNode<T, K>* tnode) { return mknode(curr->data.color, reprGetLeft(curr), tnode, curr->data); }));
            }
        }

        static PosRBNode<T, K>* insblacken(InsertResult rr)
        {
            if(rr.tnode->data.color == RColor::Black) {
                return const_cast<PosRBNode<T, K>*>(rr.tnode);
            }
            else {
                return mknode(RColor::Black, reprGetLeft(rr.tnode), reprGetRight(rr.tnode), rr.tnode->data);
            }
        }

        // double red violation on the LL side  (CC (R (R a x b) y c) z d) = T (CC (B a x b) y (B c z d))
        static DeleteResult delbalancehelper_RR_LL(const PosRBNode<T, K>* cur)
        {
            assert(cur != nullptr);

            if(isLeafType(cur)) {
                return emptyDeleteResult;
            }
            else {
                const PosRBTreeNode<T, K>* tnode = asNodeType(cur);

                const PosRBNode<T, K>* l = reprGetLeft(tnode);
                if(l == nullptr || l->data.color != RColor::Red) {
                    return emptyDeleteResult;
                }

                const PosRBNode<T, K>* ll = reprGetLeft(l);
                if(ll == nullptr || ll->data.color != RColor::Red) {
                    return emptyDeleteResult;
                }

                return DeleteResult::makeDone(
                    mknode(cur->data.color,
                        mkcopynode(RColor::Black, reprGetLeft(ll), reprGetRight(ll), ll->data), 
                        mkcopynode(RColor::Black, reprGetRight(l), reprGetRight(tnode), tnode->data),
                        l->data
                    )
                );
            }
        }

        // double red violation on the LR side  (CC (R a x (R b y c)) z d) = T (CC (B a x b) y (B c z d))
        static DeleteResult delbalancehelper_RR_LR(const PosRBNode<T, K>* cur)
        {
            assert(cur != nullptr);

            if(isLeafType(cur)) {
                return emptyDeleteResult;
            }
            else {
                const PosRBTreeNode<T, K>* tnode = asNodeType(cur);

                const PosRBNode<T, K>* l  = reprGetLeft(tnode);
                if(l == nullptr || l->data.color != RColor::Red) {
                    return emptyDeleteResult;
                }

                const PosRBNode<T, K>* lr = reprGetRight(l);
                if(lr == nullptr || lr->data.color != RColor::Red) {
                    return emptyDeleteResult;
                }

                return DeleteResult::makeDone(
                    mknode(cur->data.color,
                        mkcopynode(RColor::Black, reprGetLeft(l), reprGetLeft(lr), l->data), 
                        mkcopynode(RColor::Black, reprGetRight(lr), reprGetRight(tnode), tnode->data),
                        lr->data
                    )
                );
            }
        }

        // double red violation on the RL side  (CC a x (R (R b y c) z d)) = T (CC (B a x b) y (B c z d))
        static DeleteResult delbalancehelper_RR_RL(const PosRBNode<T, K>* cur)
        {
            assert(cur != nullptr);

            if(isLeafType(cur)) {
                return emptyDeleteResult;
            }
            else {
                const PosRBTreeNode<T, K>* tnode = asNodeType(cur);

                const PosRBNode<T, K>* r = reprGetRight(tnode);
                if(r == nullptr || r->data.color != RColor::Red) {
                    return emptyDeleteResult;
                }

                const PosRBNode<T, K>* rl = reprGetLeft(r);
                if(rl == nullptr || rl->data.color != RColor::Red) {
                    return emptyDeleteResult;
                }

                return DeleteResult::makeDone(
                    mknode(cur->data.color,
                        mkcopynode(RColor::Black, reprGetLeft(tnode), reprGetLeft(rl), tnode->data), 
                        mkcopynode(RColor::Black, reprGetRight(rl), reprGetRight(r), r->data),
                        rl->data
                    )
                );
            }
        }

        // double red violation on the RR side balance (B a x (R b y (R c z d))) = T (R (B a x b) y (B c z d))
        static DeleteResult delbalancehelper_RR_RR(const PosRBNode<T, K>* cur)
        {
            assert(cur != nullptr);

            if(isLeafType(cur)) {
                return emptyDeleteResult;
            }
            else {
                const PosRBTreeNode<T, K>* tnode = asNodeType(cur);

                const PosRBNode<T, K>* r = reprGetRight(tnode);
                if(r == nullptr || r->data.color != RColor::Red) {
                    return emptyDeleteResult;
                }

                const PosRBNode<T, K>* rr = reprGetRight(r);
                if(rr == nullptr || rr->data.color != RColor::Red) {
                    return emptyDeleteResult;
                }

                return DeleteResult::makeDone(
                    mknode(cur->data.color,
                        mkcopynode(RColor::Black, reprGetLeft(tnode), reprGetLeft(r), tnode->data), 
                        mkcopynode(RColor::Black, reprGetLeft(rr), reprGetRight(rr), rr->data),
                        r->data
                    )
                );
            }
        }

        // Just roll up the black nodes -- balance (R a x b) = D (B a x b)
        static DeleteResult delbalancehelper_S_R(const PosRBNode<T, K>* cur)
        {
            assert(cur != nullptr);

            if(cur->data.color != RColor::Red) {
                return emptyDeleteResult;
            }

            return DeleteResult::makeDone(
                mkcopynode(RColor::Black, reprGetLeft(cur), reprGetRight(cur), cur->data)
            );
        }

        // Tentatively roll up the red nodes -- balance (CC a x b) = T (CC a x b)
        static DeleteResult delbalancehelper_S_B(const PosRBNode<T, K>* cur)
        {
            assert(cur != nullptr);

            return DeleteResult::makeShort(cur);
        }

        static DeleteResult delbalance(const PosRBNode<T, K>* cur)
        {
            DeleteResult res_rr_ll = delbalancehelper_RR_LL(cur);
            if(!res_rr_ll.isEmpty()) {
                return res_rr_ll;
            }

            DeleteResult res_rr_lr = delbalancehelper_RR_LR(cur);
            if(!res_rr_lr.isEmpty()) {
                return res_rr_lr;
            }

            DeleteResult res_rr_rl = delbalancehelper_RR_RL(cur);
            if(!res_rr_rl.isEmpty()) {
                return res_rr_rl;
            }
            
            DeleteResult res_rr_rr = delbalancehelper_RR_RR(cur);
            if(!res_rr_rr.isEmpty()) {
                return res_rr_rr;
            }

            DeleteResult res_s_r = delbalancehelper_S_R(cur);
            if(!res_s_r.isEmpty()) {
                return res_s_r;
            }

            return delbalancehelper_S_B(cur);
        }

        static DeleteResult eqL(const DeleteResult& rres)
        {
            if(rres.isDone()) {
                return rres;
            }

            const PosRBNode<T, K>* curr = rres.tnode;

            if(curr == nullptr || isLeafType(curr)) {
                return DeleteResult::makeDone(curr);
            }
            else {
                const PosRBTreeNode<T, K>* tnode = asNodeType(curr);
                const PosRBNode<T, K>* r = reprGetRight(tnode);
                const PosRBNode<T, K>* l = reprGetLeft(tnode);

                const auto lheight = reprGetBHeight(reprGetLeft(tnode));
                const auto rheight = reprGetBHeight(reprGetRight(tnode));

                if(lheight == rheight) {
                    return DeleteResult::makeDone(curr);
                }
                assert(r != nullptr); //if it is then how is r taller than l?

                if(r->data.color == RColor::Black) {
                    // shorten right (N CC k a x (B b y c)) = delbalance (N CC a x (R b y c))
                    return delbalance(mknode(tnode->data.color, 
                        reprGetLeft(tnode), 
                        mknode(RColor::Red, reprGetLeft(r), reprGetRight(r), r->data), 
                        tnode->data)
                    );
                }
                else {
                    // rotate left and increase black height on rec-repair
                    DeleteResult neql = eqL(DeleteResult::makeShort(mknode(RColor::Red, reprGetLeft(tnode), reprGetLeft(r), tnode->data)));
                    return neql.apply([r](const PosRBNode<T, K>* anode) { return mknode(RColor::Black, anode, reprGetRight(r), r->data); });
                }
            }
        }

        static DeleteResult eqR(const DeleteResult& rres)
        {
            if(rres.isDone()) {
                return rres;
            }

            const PosRBNode<T, K>* curr = rres.tnode;

            if(curr == nullptr || isLeafType(curr)) {
                return DeleteResult::makeDone(curr);
            }
            else {
                const PosRBTreeNode<T, K>* tnode = asNodeType(curr);
                const PosRBNode<T, K>* r = reprGetRight(tnode);
                const PosRBNode<T, K>* l = reprGetLeft(tnode);

                const auto lheight = reprGetBHeight(reprGetLeft(tnode));
                const auto rheight = reprGetBHeight(reprGetRight(tnode));

                if(lheight == rheight) {
                    return DeleteResult::makeDone(curr);
                }
                assert(l != nullptr); //if it is then how is l taller than r?

                if(l->data.color == RColor::Black) {
                    // shorten right (N CC (B a x b) y c) = delbalance (N CC (R a x b) y c)
                    return delbalance(mknode(tnode->data.color, 
                        mknode(RColor::Red, reprGetLeft(l), reprGetRight(l), l->data),
                        reprGetRight(tnode),  
                        tnode->data)
                    );
                }
                else {
                    // rotate right and increase black height on rec-repair
                    DeleteResult neqr = eqR(DeleteResult::makeShort(mknode(RColor::Red, reprGetRight(l), reprGetRight(tnode), tnode->data)));
                    return neqr.apply([l](const PosRBNode<T, K>* bnode) { return mknode(RColor::Black, reprGetLeft(l), bnode, l->data); });
                }
            }
        }

        static PosRBNode<T, K>* delblacken(DeleteResult rr)
        {
            if(rr.tnode == nullptr || rr.tnode->data.color == RColor::Black) {
                return const_cast<PosRBNode<T, K>*>(rr.tnode);
            }
            else {
                return mknode(RColor::Black, reprGetLeft(rr.tnode), reprGetRight(rr.tnode), rr.tnode->data);
            }
        }

        static DeleteResult delfrontrec(const PosRBNode<T, K>* curr)
        {
            assert(curr != nullptr);

            const PosRBNode<T, K>* l = reprGetLeft(curr);
            if(l == nullptr) {
                if(curr->data.dcount > 1) {
                    return DeleteResult::makeDone(copyNodeReplaceData(curr, curr->data.delfront()));
                }
                else {
                    if(curr->data.color == RColor::Red) {
                        return DeleteResult::makeDone(reprGetRight(curr));
                    }
                    else {
                        const PosRBNode<T, K>* r = reprGetRight(curr);
                        if(r == nullptr || r->data.color == RColor::Black) {
                            return DeleteResult::makeShort(r); //node is removed but right is already null/black -- no black height issue
                        }
                        else {
                            return DeleteResult::makeDone(mkcopynode(RColor::Black, reprGetLeft(r), reprGetRight(r), r->data)); //black removed but l is made black so same bheight
                        }
                    }
                }
            }
            else {
                const PosRBTreeNode<T, K>* tnode = asNodeType(curr);

                DeleteResult ap = delfrontrec(l);
                return eqL(ap.apply([tnode](const PosRBNode<T, K>* anode) { return mknode(tnode->data.color, anode, reprGetRight(tnode), tnode->data); }));
            }
        }

        static DeleteResult delbackrec(const PosRBNode<T, K>* curr)
        {
            assert(curr != nullptr);

            const PosRBNode<T, K>* r = reprGetRight(curr);
            if(r == nullptr) {
                if(curr->data.dcount > 1) {
                    return DeleteResult::makeDone(copyNodeReplaceData(curr, curr->data.delback()));
                }
                else {
                    if(curr->data.color == RColor::Red) {
                        return DeleteResult::makeDone(reprGetLeft(curr));
                    }
                    else {
                        const PosRBNode<T, K>* l = reprGetLeft(curr);
                        if(l == nullptr || l->data.color == RColor::Black) {
                            return DeleteResult::makeShort(l); //node is removed but left is already null/black -- no black height issue
                        }
                        else {
                            return DeleteResult::makeDone(mkcopynode(RColor::Black, reprGetLeft(l), reprGetRight(l), l->data)); //black removed but l is made black so same bheight
                        }
                    }
                }
            }
            else {
                const PosRBTreeNode<T, K>* tnode = asNodeType(curr);

                DeleteResult ap = delbackrec(r);
                return eqR(ap.apply([tnode](const PosRBNode<T, K>* bnode) { return mknode(tnode->data.color, reprGetLeft(tnode), bnode, tnode->data); }));
            }
        }

        static DeleteResult delminnoderec(const PosRBNode<T, K>* curr, PosRBData<T, K>& nodedata)
        {
            assert(curr != nullptr);

            const PosRBNode<T, K>* l = reprGetLeft(curr);
            if(l == nullptr) {
                nodedata = curr->data;

                if(curr->data.color == RColor::Red) {
                    return DeleteResult::makeDone(reprGetRight(curr));
                }
                else {
                    const PosRBNode<T, K>* r = reprGetRight(curr);
                    if(r == nullptr || r->data.color == RColor::Black) {
                        return DeleteResult::makeShort(r); //node is removed but right is already null/black -- no black height issue
                    }
                    else {
                        return DeleteResult::makeDone(mkcopynode(RColor::Black, reprGetLeft(r), reprGetRight(r), r->data)); //black removed but l is made black so same bheight
                    }
                }
            }
            else {
                const PosRBTreeNode<T, K>* tnode = asNodeType(curr);

                DeleteResult ap = delminnoderec(l, nodedata);
                return eqL(ap.apply([tnode](const PosRBNode<T, K>* anode) { return mknode(tnode->data.color, anode, reprGetRight(tnode), tnode->data); }));
            }
        }

        static DeleteResult delmaxnoderec(const PosRBNode<T, K>* curr, PosRBData<T, K>& nodedata)
        {
            assert(curr != nullptr);

            const PosRBNode<T, K>* r = reprGetRight(curr);
            if(r == nullptr) {
                nodedata = curr->data;

                if(curr->data.color == RColor::Red) {
                    return DeleteResult::makeDone(reprGetLeft(curr));
                }
                else {
                    const PosRBNode<T, K>* l = reprGetLeft(curr);
                    if(l == nullptr || l->data.color == RColor::Black) {
                        return DeleteResult::makeShort(l); //node is removed but left is already null/black -- no black height issue
                    }
                    else {
                        return DeleteResult::makeDone(mkcopynode(RColor::Black, reprGetLeft(l), reprGetRight(l), l->data)); //black removed but l is made black so same bheight
                    }
                }
            }
            else {
                const PosRBTreeNode<T, K>* tnode = asNodeType(curr);

                DeleteResult ap = delmaxnoderec(r, nodedata);
                return eqR(ap.apply([tnode](const PosRBNode<T, K>* bnode) { return mknode(tnode->data.color, reprGetLeft(tnode), bnode, tnode->data); }));
            }
        }

        static PosRBNode<T, K>* setrec(const PosRBNode<T, K>* curr, int64_t index, const T& value)
        {
            std::vector<std::pair<const PosRBNode<T, K>*, std::pair<bool, bool>>> path;
            while(true) {
                const PosRBNode<T, K>* l = reprGetLeft(curr);
                int64_t lcount = reprGetCount(l);

                if(index < lcount) {
                    path.push_back(std::make_pair(curr, std::make_pair(true, false)));
                    curr = l;
                }
                else if(index >= lcount + curr->data.dcount) {
                    path.push_back(std::make_pair(curr, std::make_pair(false, true)));
                    index -= (lcount + curr->data.dcount);
                    curr = reprGetRight(curr);
                }
                else {
                    break; //index is within the current node
                }
            }

            //set the value at the specified index within the current node
            PosRBNode<T, K>* nnode = copyNodeReplaceData(curr, curr->data.set(index, value));

            //go back up the path and update each node in the path with the new value
            while(!path.empty()) {
                std::pair<const PosRBNode<T, K>*, std::pair<bool, bool>> pp = path.back();
                path.pop_back();

                if(pp.second.first) {
                    // Update the left child
                    nnode = mkcopynode(pp.first->data.color, nnode, reprGetRight(pp.first), pp.first->data);
                }
                else {
                    // Update the right child
                    nnode = mkcopynode(pp.first->data.color, reprGetLeft(pp.first), nnode, pp.first->data);
                }
            }

            return nnode;
        }

        static bool reccontains(const PosRBNode<T, K>* curr, const T& v)
        {
            if(curr == nullptr) {
                return false;
            }

            if(isLeafType(curr)) {
                return curr->data.contains(v);
            }
            else {
                bool containsleft = reccontains(reprGetLeft(curr), v);
                if(containsleft) {
                    return true;
                }

                bool containsmid = curr->data.contains(v);
                if(containsmid) {
                    return true;
                }

                bool containsright = reccontains(reprGetRight(curr), v);
                if(containsright) {
                    return true;
                }

                return false;
            }
        }

        template<bool SafeSimplePred, typename Pred>
        static bool recfind(const PosRBNode<T, K>* curr, Pred p, T& res)
        {
            if(curr == nullptr) {
                return false;
            }

            if(isLeafType(curr)) {
                return curr->data.template find<SafeSimplePred, Pred>(p, res);
            }
            else {
                bool foundleft = recfind<SafeSimplePred, Pred>(reprGetLeft(curr), p, res);
                if(foundleft) {
                    return true;
                }

                bool foundmid = curr->data.template find<SafeSimplePred, Pred>(p, res);
                if(foundmid) {
                    return true;
                }

                bool foundright = recfind<SafeSimplePred, Pred>(reprGetRight(curr), p, res);
                if(foundright) {
                    return true;
                }

                return false;
            }
        }

        template<bool SafeSimplePred, typename Pred>
        static bool recallOf(const PosRBNode<T, K>* curr, Pred p)
        {
            if(curr == nullptr) {
                return true;
            }

            if(isLeafType(curr)) {
                return curr->data.template allOf<SafeSimplePred, Pred>(p);
            }
            else {
                bool allleft = recallOf<SafeSimplePred, Pred>(reprGetLeft(curr), p);
                if(!allleft) {
                    return false;
                }

                bool allmid = curr->data.template allOf<SafeSimplePred, Pred>(p);
                if(!allmid) {
                    return false;
                }

                bool allright = recallOf<SafeSimplePred, Pred>(reprGetRight(curr), p);
                if(!allright) {
                    return false;
                }

                return true;
            }
        }

        template<bool SafeSimplePred, typename Pred>
        static bool recnoneOf(const PosRBNode<T, K>* curr, Pred p)
        {
            if(curr == nullptr) {
                return true;
            }

            if(isLeafType(curr)) {
                return curr->data.template noneOf<SafeSimplePred, Pred>(p);
            }
            else {
                bool noneleft = recnoneOf<SafeSimplePred, Pred>(reprGetLeft(curr), p);
                if(!noneleft) {
                    return false;
                }

                bool nonemid = curr->data.template noneOf<SafeSimplePred, Pred>(p);
                if(!nonemid) {
                    return false;
                }

                bool noneright = recnoneOf<SafeSimplePred, Pred>(reprGetRight(curr), p);
                if(!noneright) {
                    return false;
                }

                return true;
            }
        }

        template<bool SafeSimplePred, typename Pred>
        static bool recsomeOf(const PosRBNode<T, K>* curr, Pred p)
        {
            if(curr == nullptr) {
                return false;
            }

            if(isLeafType(curr)) {
                return curr->data.template someOf<SafeSimplePred, Pred>(p);
            }
            else {
                bool someleft = recsomeOf<SafeSimplePred, Pred>(reprGetLeft(curr), p);
                if(someleft) {
                    return true;
                }

                bool somemid = curr->data.template someOf<SafeSimplePred, Pred>(p);
                if(somemid) {
                    return true;
                }

                bool someright = recsomeOf<SafeSimplePred, Pred>(reprGetRight(curr), p);
                if(someright) {
                    return true;
                }

                return false;
            }
        }

        template<bool SafeSimpleFn, typename U, uint32_t UTreeID, typename Fn>
        static PosRBNode<U, K>* recmap(const PosRBNode<T, K>* curr, Fn f)
        {
            if(curr == nullptr) {
                return nullptr;
            }

            if(isLeafType(curr)) {
                return PosRBTree<U, K, UTreeID>::mkcopynode(curr->data.color, nullptr, nullptr, curr->data.template map<SafeSimpleFn, U, Fn>(f));
            }
            else {
                const PosRBNode<U, K>* nleft = recmap<SafeSimpleFn, U, UTreeID, Fn>(reprGetLeft(curr), f);
                const PosRBData<U, K> ndata = curr->data.template map<SafeSimpleFn, U, Fn>(f);
                const PosRBNode<U, K>* nright = recmap<SafeSimpleFn, U, UTreeID, Fn>(reprGetRight(curr), f);

                return PosRBTree<U, K, UTreeID>::mkcopynode(curr->data.color, nleft, nright, ndata);
            }
        }

        template<bool SafeSimpleFn, typename U, uint32_t UTreeID, typename Fn>
        static PosRBNode<U, K>* recmapIdx(const PosRBNode<T, K>* curr, int64_t sidx, Fn f)
        {
            if(curr == nullptr) {
                return nullptr;
            }

            if(isLeafType(curr)) {
                return PosRBTree<U, K, UTreeID>::mkcopynode(curr->data.color, nullptr, nullptr, curr->data.template mapIdx<SafeSimpleFn, U, Fn>(sidx, f));
            }
            else {
                const int64_t leftCount = reprGetCount(reprGetLeft(curr));
                const int64_t midCount = curr->data.dcount;

                const PosRBNode<U, K>* nleft = recmapIdx<SafeSimpleFn, U, UTreeID, Fn>(reprGetLeft(curr), sidx, f);
                const PosRBData<U, K> ndata = curr->data.template mapIdx<SafeSimpleFn, U, Fn>(sidx + leftCount, f);
                const PosRBNode<U, K>* nright = recmapIdx<SafeSimpleFn, U, UTreeID, Fn>(reprGetRight(curr), sidx + leftCount + midCount, f);
                
                return PosRBTree<U, K, UTreeID>::mkcopynode(curr->data.color, nleft, nright, ndata);
            }
        }

        template <bool SafeSimpleFn, typename Cmp>
        static T recminfun(const PosRBNode<T, K>* curr, const T& cmin, Cmp cmp)
        {
            if(curr == nullptr) {
                return cmin;
            }

            if(isLeafType(curr)) {
                return curr->data.template minfun<SafeSimpleFn>(cmp);
            }
            else {
                T leftMin = recminfun<SafeSimpleFn>(reprGetLeft(curr), cmin, cmp);
                T midMin = curr->data.template minfun<SafeSimpleFn>(cmp);
                T rightMin = recminfun<SafeSimpleFn>(reprGetRight(curr), cmin, cmp);

                return std::min({leftMin, midMin, rightMin}, cmp);
            }
        }

        template <bool SafeSimpleFn, typename Cmp>
        static T recmaxfun(const PosRBNode<T, K>* curr, const T& cmax, Cmp cmp)
        {
            if(curr == nullptr) {
                return cmax;
            }

            if(isLeafType(curr)) {
                return curr->data.template maxfun<SafeSimpleFn>(cmp);
            }
            else {
                T leftMax = recmaxfun<SafeSimpleFn>(reprGetLeft(curr), cmax, cmp);
                T midMax = curr->data.template maxfun<SafeSimpleFn>(cmp);
                T rightMax = recmaxfun<SafeSimpleFn>(reprGetRight(curr), cmax, cmp);

                return std::max({leftMax, midMax, rightMax}, cmp);
            }
        }

        static T recsum(const PosRBNode<T, K>* curr, T acc)
        {
            if(curr == nullptr) {
                return acc;
            }

            if(isLeafType(curr)) {
                return curr->data.sum(acc);
            }
            else {
                T leftSum = recsum(reprGetLeft(curr), acc);
                T midSum = curr->data.sum(leftSum);
                T rightSum = recsum(reprGetRight(curr), midSum);

                return rightSum;
            }
        }

        static PosRBNode<T, K>* recsumprefix(const PosRBNode<T, K>* curr, T& csum)
        {
            if(curr == nullptr) {
                return nullptr;
            }

            if(isLeafType(curr)) {
                return PosRBTree<T, K, TreeID>::mkcopynode(curr->data.color, nullptr, nullptr, curr->data.template sumprefix(csum));
            }
            else {
                const PosRBNode<T, K>* nleft = recsumprefix(reprGetLeft(curr), csum);
                const PosRBData<T, K> ndata = curr->data.template sumprefix(csum);
                const PosRBNode<T, K>* nright = recsumprefix(reprGetRight(curr), csum);

                return PosRBTree<T, K, TreeID>::mkcopynode(curr->data.color, nleft, nright, ndata);
            }
        }

        template <bool SafeSimpleFn, typename Fn>
        static T recreduce_bin(const PosRBNode<T, K>* curr, const T& acc, Fn op)
        {
            if(curr == nullptr) {
                return acc;
            }

            if(isLeafType(curr)) {
                return curr->data.template reduce_bin<SafeSimpleFn>(acc, op);
            }
            else {
                T leftSum = recreduce_bin<SafeSimpleFn>(reprGetLeft(curr), acc, op);
                T midSum = curr->data.template reduce_bin<SafeSimpleFn>(leftSum, op);
                T rightSum = recreduce_bin<SafeSimpleFn>(reprGetRight(curr), midSum, op);

                return rightSum;
            }
        }

        template<bool SafeSimpleFn, typename U, typename Fn>
        static U recreduce_std(const PosRBNode<T, K>* curr, const U& acc, Fn op)
        {
            if(curr == nullptr) {
                return acc;
            }

            if(isLeafType(curr)) {
                return curr->data.template reduce_std<SafeSimpleFn>(acc, op);
            }
            else {
                U leftacc = recreduce_std<SafeSimpleFn, U, Fn>(reprGetLeft(curr), acc, op);
                U midacc = curr->data.template reduce_std<SafeSimpleFn>(leftacc, op);
                U rightacc = recreduce_std<SafeSimpleFn, U, Fn>(reprGetRight(curr), midacc, op);

                return rightacc;
            }
        }

        template<bool SafeSimpleFn, typename U, typename Fn>
        static U recreduce_std_reverse(const PosRBNode<T, K>* curr, const U& acc, Fn op)
        {
            if(curr == nullptr) {
                return acc;
            }

            if(isLeafType(curr)) {
                return curr->data.template reduce_std_reverse<SafeSimpleFn>(acc, op);
            }
            else {
                U rightacc = recreduce_std_reverse<SafeSimpleFn, U, Fn>(reprGetRight(curr), acc, op);
                U midacc = curr->data.template reduce_std_reverse<SafeSimpleFn>(rightacc, op);
                U leftacc = recreduce_std_reverse<SafeSimpleFn, U, Fn>(reprGetLeft(curr), midacc, op);

                return leftacc;
            }
        }

        template<bool SafeSimpleFn, typename E, typename Fn>
        static void recreduce_envref(const PosRBNode<T, K>* curr, E& ev, Fn op)
        {
            if(curr == nullptr) {
                return;
            }

            if(isLeafType(curr)) {
                curr->data.template reduce_envref<SafeSimpleFn>(ev, op);
            }
            else {
                recreduce_envref<SafeSimpleFn>(reprGetLeft(curr), ev, op);
                curr->data.template reduce_envref<SafeSimpleFn>(ev, op);
                recreduce_envref<SafeSimpleFn>(reprGetRight(curr), ev, op);
            }
        }

        template<bool SafeSimpleFn, typename E, typename Fn>
        static void recreduce_envref_reverse(const PosRBNode<T, K>* curr, E& ev, Fn op)
        {
            if(curr == nullptr) {
                return;
            }

            if(isLeafType(curr)) {
                curr->data.template reduce_envref_reverse<SafeSimpleFn>(ev, op);
            }
            else {
                recreduce_envref_reverse<SafeSimpleFn>(reprGetRight(curr), ev, op);
                curr->data.template reduce_envref_reverse<SafeSimpleFn>(ev, op);
                recreduce_envref_reverse<SafeSimpleFn>(reprGetLeft(curr), ev, op);
            }
        }

        template<bool SafeSimpleFn, typename E, typename U, typename Fn>
        static U recreduce_full(const PosRBNode<T, K>* curr, E& ev, const U& acc, Fn op)
        {
            if(curr == nullptr) {
                return acc;
            }

            if(isLeafType(curr)) {
                return curr->data.template reduce_full<SafeSimpleFn>(ev, acc, op);
            }
            else {
                U leftacc = recreduce_full<SafeSimpleFn>(reprGetLeft(curr), ev, acc, op);
                U midacc = curr->data.template reduce_full<SafeSimpleFn>(ev, leftacc, op);
                U rightacc = recreduce_full<SafeSimpleFn>(reprGetRight(curr), ev, midacc, op);

                return rightacc;
            }
        }

        template<bool SafeSimpleFn, typename E, typename U, typename Fn>
        static U recreduce_full_reverse(const PosRBNode<T, K>* curr, E& ev, const U& acc, Fn op)
        {
            if(curr == nullptr) {
                return acc;
            }

            if(isLeafType(curr)) {
                return curr->data.template reduce_full_reverse<SafeSimpleFn>(ev, acc, op);
            }
            else {
                U rightacc = recreduce_full_reverse<SafeSimpleFn>(reprGetRight(curr), ev, acc, op);
                U midacc = curr->data.template reduce_full_reverse<SafeSimpleFn>(ev, rightacc, op);
                U leftacc = recreduce_full_reverse<SafeSimpleFn>(reprGetLeft(curr), ev, midacc, op);

                return leftacc;
            }
        }

        template<bool SafeSimpleFn, typename E, typename U, uint32_t UTreeID, typename Fn>
        static PosRBNode<U, K>* rectransduce(const PosRBNode<T, K>* curr, E& ev, Fn op)
        {
            if(curr == nullptr) {
                return nullptr;
            }

            if(isLeafType(curr)) {
                return PosRBTree<U, K, UTreeID>::mkcopynode(curr->data.color, nullptr, nullptr, curr->data.template transduce<SafeSimpleFn, E, U, Fn>(ev, op));
            }
            else {
                const PosRBNode<U, K>* nleft = rectransduce<SafeSimpleFn, E, U, UTreeID, Fn>(reprGetLeft(curr), ev, op);
                const PosRBData<U, K> ndata = curr->data.template transduce<SafeSimpleFn, E, U, Fn>(ev, op);
                const PosRBNode<U, K>* nright = rectransduce<SafeSimpleFn, E, U, UTreeID, Fn>(reprGetRight(curr), ev, op);

                return PosRBTree<U, K, UTreeID>::mkcopynode(curr->data.color, nleft, nright, ndata);
            }
        }

        template<bool SafeSimpleFn, typename E, typename U, uint32_t UTreeID, typename Fn>
        static PosRBNode<U, K>* rectransduce_reverse(const PosRBNode<T, K>* curr, E& ev, Fn op)
        {
            if(curr == nullptr) {
                return nullptr;
            }

            if(isLeafType(curr)) {
                return PosRBTree<U, K, UTreeID>::mkcopynode(curr->data.color, nullptr, nullptr, curr->data.template transduce_reverse<SafeSimpleFn, E, U, Fn>(ev, op));
            }
            else {
                const PosRBNode<U, K>* nright = rectransduce_reverse<SafeSimpleFn, E, U, UTreeID, Fn>(reprGetRight(curr), ev, op);
                const PosRBData<U, K> ndata = curr->data.template transduce_reverse<SafeSimpleFn, E, U, Fn>(ev, op);
                const PosRBNode<U, K>* nleft = rectransduce_reverse<SafeSimpleFn, E, U, UTreeID, Fn>(reprGetLeft(curr), ev, op);

                return PosRBTree<U, K, UTreeID>::mkcopynode(curr->data.color, nleft, nright, ndata);
            }
        }

        template<bool SafeSimpleFn, typename U, typename Fn, typename Op>
        static U recmapreduce(const PosRBNode<T, K>* curr, const U& acc, Fn f, Op op)
        {
            if(curr == nullptr) {
                return acc;
            }

            if(isLeafType(curr)) {
                return curr->data.template mapreduce<SafeSimpleFn>(acc, f, op);
            }
            else {
                U leftacc = recmapreduce<SafeSimpleFn, U, Fn, Op>(reprGetLeft(curr), acc, f, op);
                U midacc = curr->data.template mapreduce<SafeSimpleFn>(leftacc, f, op);
                U rightacc = recmapreduce<SafeSimpleFn, U, Fn, Op>(reprGetRight(curr), midacc, f, op);

                return rightacc;
            }
        }

        template<bool SafeSimpleFn, typename U, typename Fn, typename Op>
        static U recmapreduceidx(const PosRBNode<T, K>* curr, const U& acc, int64_t sidx, Fn f, Op op)
        {
            if(curr == nullptr) {
                return acc;
            }

            if(isLeafType(curr)) {
                return curr->data.template mapreduceidx<SafeSimpleFn>(acc, sidx, f, op);
            }
            else {
                const int64_t leftCount = reprGetCount(reprGetLeft(curr));
                const int64_t midCount = curr->data.dcount;
                
                U leftacc = recmapreduceidx<SafeSimpleFn, U, Fn, Op>(reprGetLeft(curr), acc, sidx, f, op);
                U midacc = curr->data.template mapreduceidx<SafeSimpleFn>(leftacc, sidx + leftCount, f, op);
                U rightacc = recmapreduceidx<SafeSimpleFn, U, Fn, Op>(reprGetRight(curr), midacc, sidx + leftCount + midCount, f, op);

                return rightacc;
            }
        }

        template<bool SafeSimpleFn, typename U, typename Fn, typename Op>
        static U reccombine(const PosRBNode<T, K>* curr, const U& acc, Op op)
        {
            if(curr == nullptr) {
                return acc;
            }

            if(isLeafType(curr)) {
                return curr->data.template combine<SafeSimpleFn>(acc, op);
            }
            else {
                U leftacc = reccombine<SafeSimpleFn, U, Fn, Op>(reprGetLeft(curr), acc, op);
                U midacc = curr->data.template combine<SafeSimpleFn>(leftacc, op);
                U rightacc = reccombine<SafeSimpleFn, U, Fn, Op>(reprGetRight(curr), midacc, op);

                return rightacc;
            }
        }

        //Only works when T is Nat/Int
        static PosRBNode<T, K>* recmkrange(int64_t count, int64_t& curr, int64_t step)
        {
            if((size_t)count <= K) {
                std::array<T, K> arr{};
                std::generate(arr.begin(), arr.begin() + count, [&curr, step]() { int64_t val = curr; curr += step; return T{val}; });

                return s_leafallocator->construct(PosRBData<T, K>(RColor::Red, 1, count, arr));
            }
            else {
                size_t dsize = (size_t)std::max((uint64_t)1, ((uint64_t)K) - 2);

                size_t remain = count - dsize;
                size_t lsize = remain / 2;
                size_t rsize = remain - lsize;

                const PosRBNode<T, K>* left = recmkrange(lsize, curr, step);
                
                std::array<T, K> arr{};
                std::generate(arr.begin(), arr.begin() + dsize, [&curr, step]() { int64_t val = curr; curr += step; return T{val}; });
                PosRBData<T, K> ndata(RColor::Black, 1, dsize, arr);
                
                const PosRBNode<T, K>* right = recmkrange(rsize, curr, step);

                return s_nodeallocator->construct(RColor::Black, computeNewBHeight_ForTreeNode(RColor::Black, left, right), computeNewCount_ForTreeNode(left, right, ndata), left, right, ndata);
            }
        }

        //Only works when T is (|X, Y|)
        template <typename IterX, typename IterY>
        static PosRBNode<T, K>* recmkzip(const IterX& l1, const IterY& l2, int64_t count)
        {
            if((size_t)count <= K) {
                IterX end1 = l1;
                std::advance(end1, count);

                std::array<T, K> arr{};
                std::transform(l1, end1, l2, arr.begin(), [](const auto& x, const auto& y) { return T{x, y}; });

                return s_leafallocator->construct(PosRBData<T, K>(RColor::Red, 1, count, arr));
            }
            else {
                size_t dsize = (size_t)std::max((uint64_t)1, ((uint64_t)K) - 2);

                size_t remain = (size_t)count - dsize;
                size_t lsize = remain / 2;
                size_t rsize = remain - lsize;

                IterX mid1x = l1;
                std::advance(mid1x, lsize);

                IterY mid1y = l2;
                std::advance(mid1y, lsize);

                IterX mid2x = mid1x;
                std::advance(mid2x, dsize);

                IterY mid2y = mid1y;
                std::advance(mid2y, dsize);

                const PosRBNode<T, K>* left = recmkzip(l1, l2, lsize);
                const PosRBNode<T, K>* right = recmkzip(mid2x, mid2y, rsize);

                std::array<T, K> arr{};
                std::transform(mid1x, mid2x, mid1y, arr.begin(), [](const auto& x, const auto& y) { return T{x, y}; });
                PosRBData<T, K> ndata(RColor::Black, 1, dsize, arr);
                return s_nodeallocator->construct(RColor::Black, computeNewBHeight_ForTreeNode(RColor::Black, left, right), computeNewCount_ForTreeNode(left, right, ndata), left, right, ndata);
            }
        }

    public:
        template <typename Iter>
        static PosRBNode<T, K>* mklargerec(Iter start, Iter end, size_t size)
        {
            if(size <= K) {
                return s_leafallocator->construct(PosRBData<T, K>(RColor::Red, 1, start, end));
            }
            else {
                size_t dsize = (size_t)std::max((uint64_t)1, ((uint64_t)K) - 2);

                size_t remain = size - dsize;
                size_t lsize = remain / 2;
                size_t rsize = remain - lsize;

                Iter mid1 = start;
                std::advance(mid1, lsize);

                Iter mid2 = mid1;
                std::advance(mid2, dsize);

                const PosRBNode<T, K>* left = mklargerec(start, mid1, lsize);
                const PosRBNode<T, K>* right = mklargerec(mid2, end, rsize);

                PosRBData<T, K> ndata(RColor::Black, 1, mid1, mid2);
                return s_nodeallocator->construct(RColor::Black, computeNewBHeight_ForTreeNode(RColor::Black, left, right), computeNewCount_ForTreeNode(left, right, ndata), left, right, ndata);
            }
        }
        
        PosRBNode<T, K>* builderPushBackLeafBlock(const std::array<T, K>& pendingdata, size_t count) const {
            return insblacken(PosRBTree<T, K, TreeID>::pushbackrec(this->root, PosRBData<T, K>(RColor::Red, 1, pendingdata.data(), pendingdata.data() + count)));
        }

        int64_t size() const
        {
            return reprGetCount(this->root);
        }

        T getFront() const
        {
            const PosRBNode<T, K>* minNode = reprGetMinNode(this->root);
            return minNode->data.data[0];
        }

        T getBack() const
        {
            const PosRBNode<T, K>* maxNode = reprGetMaxNode(this->root);
            return maxNode->data.data[maxNode->data.dcount - 1];
        }

        T get(int64_t index) const
        {
            return reprGetIndexValue(index, this->root);
        }

        PosRBTree<T, K, TreeID> pushFront(const T& value) const
        {
            PosRBNode<T, K>* root = insblacken(pushfrontrec(this->root, value));

            BSQ_IF_ENABLED(RB_INVARIANT_VALIDATE, debugAssertInvariants(root, reprGetCount(this->root) + 1));
            return PosRBTree<T, K, TreeID>{root};
        }

        PosRBTree<T, K, TreeID> pushBack(const T& value) const
        {
            PosRBNode<T, K>* root = insblacken(pushbackrec(this->root, value));

            BSQ_IF_ENABLED(RB_INVARIANT_VALIDATE, debugAssertInvariants(root, reprGetCount(this->root) + 1));
            return PosRBTree<T, K, TreeID>{root};
        }

        PosRBTree<T, K, TreeID> insert(int64_t index, const T& value) const
        {
            PosRBNode<T, K>* root = insblacken(insertrec(this->root, index, value));

            BSQ_IF_ENABLED(RB_INVARIANT_VALIDATE, debugAssertInvariants(root, reprGetCount(this->root) + 1));
            return PosRBTree<T, K, TreeID>{root};
        }

        PosRBTree<T, K, TreeID> set(int64_t index, const T& value) const
        {
            PosRBNode<T, K>* root = setrec(this->root, index, value);

            BSQ_IF_ENABLED(RB_INVARIANT_VALIDATE, debugAssertInvariants(root, reprGetCount(this->root)));
            return PosRBTree<T, K, TreeID>{root};
        }

        PosRBTree<T, K, TreeID> deleteFront() const
        {
            PosRBNode<T, K>* root = delblacken(delfrontrec(this->root));

            BSQ_IF_ENABLED(RB_INVARIANT_VALIDATE, debugAssertInvariants(root, reprGetCount(this->root) - 1));
            return PosRBTree<T, K, TreeID>{root};
        }

        PosRBTree<T, K, TreeID> deleteBack() const
        {
            PosRBNode<T, K>* root = delblacken(delbackrec(this->root));

            BSQ_IF_ENABLED(RB_INVARIANT_VALIDATE, debugAssertInvariants(root, reprGetCount(this->root) - 1));
            return PosRBTree<T, K, TreeID>{root};
        }

        static PosRBTree<T, K, TreeID> append(PosRBTree<T, K, TreeID> l, PosRBTree<T, K, TreeID> r)
        {
            bool lleaf = PosRBTree<T, K, TreeID>::isLeafType(l.root);
            bool rleaf = PosRBTree<T, K, TreeID>::isLeafType(r.root);

            PosRBNode<T, K>* nroot = nullptr;
            if(lleaf && rleaf) {
                if((size_t)(l.root->data.dcount + r.root->data.dcount) <= K) {
                    nroot = PosRBTree<T, K, TreeID>::mkinitial_append(l.root->data.data.cbegin(), l.root->data.data.cbegin() + l.root->data.dcount, r.root->data.data.cbegin(), r.root->data.data.cbegin() + r.root->data.dcount);
                }
                else {
                    if(l.root->data.dcount < r.root->data.dcount) {
                        //insert the left leaf into the right "tree"
                        nroot = insblacken(PosRBTree<T, K, TreeID>::pushfrontrec(r.root, PosRBData<T, K>(RColor::Red, 1, l.root->data)));
                    }
                    else {
                        //insert the right leaf into the left "tree"
                        nroot = insblacken(PosRBTree<T, K, TreeID>::pushbackrec(l.root, PosRBData<T, K>(RColor::Red, 1, r.root->data)));
                    }
                }
            }
            else {
                if(lleaf) {
                    //insert the left leaf into the right tree
                    nroot = insblacken(PosRBTree<T, K, TreeID>::pushfrontrec(r.root, PosRBData<T, K>(RColor::Red, 1, l.root->data)));
                }
                else if(rleaf) {
                    //insert the right leaf into the left tree
                    nroot = insblacken(PosRBTree<T, K, TreeID>::pushbackrec(l.root, PosRBData<T, K>(RColor::Red, 1, r.root->data)));
                }
                else {
                    auto lbh = reprGetBHeight(l.root);
                    auto rbh = reprGetBHeight(r.root);

                    if(lbh <= rbh) {
                        //insert the left tree into the right tree

                        PosRBData<T, K> ndata{};
                        PosRBNode<T, K>* nright = delblacken(PosRBTree<T, K, TreeID>::delminnoderec(r.root, ndata));
                        assert(reprGetBHeight(l.root) <= reprGetBHeight(nright));

                        nroot = insblacken(PosRBTree<T, K, TreeID>::joinleftrec(nright, l.root, ndata, reprGetBHeight(l.root)));
                    }
                    else {
                        //insert the right tree into the left tree

                        PosRBData<T, K> ndata{};
                        PosRBNode<T, K>* nleft = delblacken(PosRBTree<T, K, TreeID>::delmaxnoderec(l.root, ndata));
                        assert(reprGetBHeight(nleft) >= reprGetBHeight(r.root));

                        nroot = insblacken(PosRBTree<T, K, TreeID>::joinrightrec(nleft, r.root, ndata, reprGetBHeight(r.root)));
                    }
                }
            }

            BSQ_IF_ENABLED(RB_INVARIANT_VALIDATE, debugAssertInvariants(nroot, reprGetCount(l.root) + reprGetCount(r.root)));
            return PosRBTree<T, K, TreeID>{nroot};
        }

        XBool contains(const T& v) const
        {
            return XBool::from(reccontains(this->root, v));
        }

        template<bool SafeSimplePred, typename Pred>
        XBool find(const Pred& p, T& res) const
        {
            return XBool::from(recfind<SafeSimplePred, Pred>(this->root, p, res));
        }

        template<bool SafeSimplePred, typename Pred>
        XBool allof(const Pred& p) const
        {
            return XBool::from(recallOf<SafeSimplePred, Pred>(this->root, p));
        }

        template<bool SafeSimplePred, typename Pred>
        XBool noneof(const Pred& p) const
        {
            return XBool::from(recnoneOf<SafeSimplePred, Pred>(this->root, p));
        }

        template<bool SafeSimplePred, typename Pred>
        XBool someof(const Pred& p) const
        {
            return XBool::from(recsomeOf<SafeSimplePred, Pred>(this->root, p));
        }

        template<bool SafeSimpleFn, typename U, uint32_t UTreeID, typename Fn>
        PosRBTree<U, K, UTreeID> map(Fn f) const
        {
            return PosRBTree<U, K, UTreeID>{recmap<SafeSimpleFn, U, UTreeID, Fn>(this->root, f)};
        }

        template<bool SafeSimpleFn, typename U, uint32_t UTreeID, typename Fn>
        PosRBTree<U, K, UTreeID> mapIdx(Fn f) const
        {
            return PosRBTree<U, K, UTreeID>{recmapIdx<SafeSimpleFn, U, UTreeID, Fn>(this->root, 0, f)};
        }

        template <bool SafeSimplePred, typename Cmp>
        T minfun(Cmp cmp) const
        {
            T cmin = this->getFront();
            return recminfun<SafeSimplePred, Cmp>(this->root, cmin, cmp);
        }

        template <bool SafeSimplePred, typename Cmp>
        T maxfun(Cmp cmp) const
        {
            T cmax = this->getFront();
            return recmaxfun<SafeSimplePred, Cmp>(this->root, cmax, cmp);
        }

        T sum() const
        {
            return recsum(this->root, T{});
        }

        PosRBTree<T, K, TreeID> sumprefix() const
        {
            T csum = T{};
            return PosRBTree<T, K, TreeID>{recsumprefix(this->root, csum)};
        }

        template <bool SafeSimpleFn, typename Op>
        T reduce_bin(const T& acc, Op op) const
        {
            return recreduce_bin<SafeSimpleFn, Op>(this->root, acc, op);
        }

        template<bool SafeSimpleFn, typename U, typename Fn>
        U reduce_std(const U& init, Fn op) const
        {
            return recreduce_std<SafeSimpleFn, U, Fn>(this->root, init, op);
        }

        template<bool SafeSimpleFn, typename U, typename Fn>
        U reduce_std_reverse(const U& init, Fn op) const
        {
            return recreduce_std_reverse<SafeSimpleFn, U, Fn>(this->root, init, op);
        }

        template<bool SafeSimpleFn, typename E, typename Fn>
        void reduce_envref(E& ev, Fn op) const
        {
            recreduce_envref<SafeSimpleFn, E, Fn>(this->root, ev, op);
        }

        template<bool SafeSimpleFn, typename E, typename Fn>
        void reduce_envref_reverse(E& ev, Fn op) const
        {
            recreduce_envref_reverse<SafeSimpleFn, E, Fn>(this->root, ev, op);
        }

        template<bool SafeSimpleFn, typename E, typename U, typename Fn>
        U reduce_full(E& ev, const U& init, Fn op) const
        {
            return recreduce_full<SafeSimpleFn, E, U, Fn>(this->root, ev, init, op);
        }

        template<bool SafeSimpleFn, typename E, typename U, typename Fn>
        U reduce_full_reverse(E& ev, const U& init, Fn op) const
        {
            return recreduce_full_reverse<SafeSimpleFn, E, U, Fn>(this->root, ev, init, op);
        }

        template<bool SafeSimpleFn, typename E, typename U, uint32_t UTreeID, typename Fn>
        PosRBTree<U, K, UTreeID> transduce(E& ev, Fn op) const
        {
            return PosRBTree<U, K, UTreeID>{rectransduce<SafeSimpleFn, E, U, UTreeID, Fn>(this->root, ev, op)};
        }

        template<bool SafeSimpleFn, typename E, typename U, uint32_t UTreeID, typename Fn>
        PosRBTree<U, K, UTreeID> transduce_reverse(E& ev, Fn op) const
        {
            return PosRBTree<U, K, UTreeID>{rectransduce_reverse<SafeSimpleFn, E, U, UTreeID, Fn>(this->root, ev, op)};
        }

        template<bool SafeSimpleFn, typename U, typename Fn, typename Op>
        U mapreduce(const U& init, Fn f, Op op) const
        {
            return recmapreduce<SafeSimpleFn, U, Fn, Op>(this->root, init, f, op);
        }

        template<bool SafeSimpleFn, typename U, typename Fn, typename Op>
        U mapreduceidx(const U& init, Fn f, Op op) const
        {
            return recmapreduceidx<SafeSimpleFn, U, Fn, Op>(this->root, init, 0, f, op);
        }

        template<bool SafeSimpleFn, typename U, typename Fn>
        U combine(const U& init, Fn op) const
        {
            return reccombine<SafeSimpleFn, U, Fn>(this->root, init, op);
        }

        //Only works when T is Nat/Int
        static PosRBTree<T, K, TreeID> mkrange(int64_t count, int64_t& curr, int64_t step)
        {
            return PosRBTree<T, K, TreeID>{recmkrange(count, curr, step)};
        }

        //Only works when T is (|X, Y|)
        template <typename IterX, typename IterY>
        static PosRBTree<T, K, TreeID> mkzip(const IterX& l1, const IterY& l2, int64_t count)
        {
            return PosRBTree<T, K, TreeID>{recmkzip(l1, l2, count)};
        }
    };

    template<typename T, size_t K, uint32_t TreeID> 
    consteval TypeInfo g_typeinfo_PosRBTree_generate(uint32_t tid, const char* tname)
    {
        return TypeInfo {
            tid,
            sizeof(PosRBTree<T, K, TreeID>),
            byteSizeToSlotCount(sizeof(PosRBTree<T, K, TreeID>)),
            LayoutTag::Ref,
            "1",
            nullptr,
            0,
            nullptr,
            0,
            TypeOpDispatchInfo{},
            tname,
            false
        };
    }
}
