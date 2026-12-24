#pragma once

#include "../../common.h"

namespace ᐸRuntimeᐳ
{
	class PageTable {
	public:
#ifdef GC_VALIDATE
		// iterating over a vector is much easier than a page table as we would
		// need to do dfs and manually construct every address
		// if necessary we can manually implement an iterator that does this
		std::vector<void*> entries;
#endif
		PageTable();
		void insert(void* addr)
		{
			const uintptr_t naddr = (uintptr_t)addr;
			const uint64_t path = naddr >> GC_BITS_IN_ADDR_FOR_PAGE;
			if(this->last_insert_path == path) {
				this->last_insert_page[path & PageTable::MASK] = (void*)1;
			}
			else {
				this->insertSlow(naddr);
			}

			GC_IF_ENABLED(GC_VALIDATE, this->entries.push_back(addr));
		}
		bool contains(void* addr)
		{
			const uintptr_t naddr = (uintptr_t)addr;
			const uint64_t path = naddr >> GC_BITS_IN_ADDR_FOR_PAGE;
			if(this->last_contains_path == path) {
				return this->last_contains_page[path & PageTable::MASK] == (void*)1;
			}
			else {
				return this->containsSlow(naddr);
			}
		}
	private:
		static constexpr size_t VIRTUAL_ADDR_SIZE = 48;
		static constexpr size_t VARIANT_ADDR_BITS = 
			VIRTUAL_ADDR_SIZE - GC_BITS_IN_ADDR_FOR_PAGE;

		// we store pointers at each position so rshift by 3 accounts for 8 byte
		// pointer size
		static constexpr size_t BITS_PER_LEVEL = GC_BITS_IN_ADDR_FOR_PAGE >> 3;

		static constexpr size_t NLEVELS = 
			std::ceil((float)VARIANT_ADDR_BITS / (float)BITS_PER_LEVEL); 
		static constexpr uintptr_t MASK = (1 << BITS_PER_LEVEL) - 1;
	
		void** root;

		void** last_insert_page;
		void** last_contains_page;
		uint64_t last_insert_path;
		uint64_t last_contains_path;

		void insertSlow(uintptr_t addr);
		bool containsSlow(uintptr_t addr);

		static size_t index(uintptr_t addr, size_t shift) 
		{ 
			return (addr >> shift) & PageTable::MASK; 
		}
	private:
		class LevelIterator {
		public: 
			void** itr;
			void** next;
			
			LevelIterator(uintptr_t _addr, void** start): 
				itr(start), next(nullptr),
				addr(_addr),
				shift(PageTable::VIRTUAL_ADDR_SIZE - PageTable::BITS_PER_LEVEL) 
			{
				assert(this->itr != nullptr);
				this->next = this->itr + this->index();
			}
			bool done() const { return this->shift == GC_BITS_IN_ADDR_FOR_PAGE; }
			LevelIterator& operator++()
			{
				this->itr = this->next; 
				this->shift -= PageTable::BITS_PER_LEVEL;
				this->next = this->itr + LevelIterator::index();
				return *this;
			}
		private:
			uintptr_t addr;
			int shift;

			int index() const { return (this->addr >> this->shift) & PageTable::MASK; }
		};
	};
}
